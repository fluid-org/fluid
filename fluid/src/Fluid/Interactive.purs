module Fluid.Interactive where

import Prelude

import Data.Either (Either(..))
import Data.Int as Int
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Nullable (Nullable, toMaybe)
import Data.Set as Set
import Data.String (Pattern(..), stripPrefix, trim)
import Data.String.CodeUnits as CodeUnits
import DepGraph (DepGraph)
import Effect (Effect)
import Effect.Aff (Aff, bracket)
import Effect.Class (liftEffect)
import Effect.Class.Console (log)
import Path (Position, Vertex(..))
import Promise.Aff (Promise, toAffE)
import Trace as Tr
import Trace.Explain (ExplanationState, contractCalleeBody, contractVertex, expandCalleeBody, expandVertex)
import Trace.Select (selectValuePath)
import Util (MayFail, (×))
import Val (Val)

foreign import data Terminal :: Type
foreign import openTerminal :: Effect Terminal
foreign import closeTerminal :: Terminal -> Effect Unit
foreign import readLineImpl :: Terminal -> Effect (Promise (Nullable String))

readLine :: Terminal -> Aff (Maybe String)
readLine terminal = toMaybe <$> toAffE (readLineImpl terminal)

data SessionCommand = Help | Quit | Toggle Vertex | At String

parseCommand :: String -> MayFail SessionCommand
parseCommand line = case name of
   "help" -> withoutArgs Help
   "quit" -> withoutArgs Quit
   "at" -> Right (At args)
   "toggle"
      | args /= "" && CodeUnits.takeWhile isWordChar args == args -> Toggle <$> parseVertex args
      | otherwise -> Left "Usage: toggle #ID"
   _ -> Left ("Unknown command " <> show name <> ". Type help for available commands.")
   where
   input = trim line
   isWordChar c = c /= ' ' && c /= '\t'
   name = CodeUnits.takeWhile isWordChar input
   args = trim (CodeUnits.dropWhile isWordChar input)
   withoutArgs command = if args == "" then Right command else Left ("Usage: " <> name)

parseVertex :: String -> MayFail Vertex
parseVertex id = case Int.fromString (fromMaybe id (stripPrefix (Pattern "#") id)) of
   Just n | n >= 0 -> Right (Vertex n)
   _ -> Left ("Invalid vertex ID: " <> id)

helpText :: String
helpText =
   "toggle #ID (toggle value visibility or open/close a callee body)\n" <>
   "at [PATH] (select a path relative to launch vertex, e.g. at [0][1,1], or omit argument to restore the initial position)\n" <>
   "help (show commands)\n" <>
   "quit (exit)"

runSession
   :: forall s
    . DepGraph Val s
   -> ExplanationState
   -> Position
   -> (ExplanationState -> Position -> { root :: Tr.TraceRef, output :: String })
   -> Aff Unit
runSession g initialState initialPosition@(base × _) render = bracket (liftEffect openTerminal) (liftEffect <<< closeTerminal) \terminal ->
   redraw terminal initialState initialPosition
   where
   redraw terminal state selected = do
      let toRender = render state selected
      log (toRender.output <> "\n")
      prompt terminal state { selected, root: toRender.root }

   prompt terminal state view = do
      input <- readLine terminal
      case trim <$> input of
         Nothing -> pure unit
         Just "" -> prompt terminal state view
         Just line -> case parseCommand line of
            Left err -> log err *> prompt terminal state view
            Right Help -> log helpText *> prompt terminal state view
            Right Quit -> pure unit
            Right (At "") -> redraw terminal state initialPosition
            Right (At path) -> case selectValuePath g base path of
               Left err -> log err *> prompt terminal state view
               Right selected -> redraw terminal state selected
            Right (Toggle vertex) -> toggle terminal state view vertex

   toggle terminal state view vertex = do
      let isRoot = case view.root of
            Tr.ValueRef (rootVertex × _) -> rootVertex == vertex
            Tr.StmtRef _ -> false --currently statement roots are not supported
      if isRoot then do
         log ("Root #" <> show vertex <> " is already open.")
         prompt terminal state view
      else
         case Map.lookup vertex g.traces of
            Just (Tr.StmtTrace _) -> toggleBody terminal state view vertex
            _ -> toggleValue terminal state view vertex

   toggleBody terminal state view vertex =
      let change = if Set.member vertex state.openedCallees then contractCalleeBody else expandCalleeBody
      in case change g state vertex of
         Left err -> log err *> prompt terminal state view
         Right next -> redraw terminal next view.selected

   toggleValue terminal state view vertex =
      let
         wasVisible = Set.member vertex state.visible
         change = if wasVisible then contractVertex else expandVertex
      in case change g state vertex of
         Left err -> do
            log err
            prompt terminal state view
         Right next -> do
            log ("Marked #" <> show vertex <> (if wasVisible then " as non-visible" else " as visible"))
            redraw terminal next view.selected
