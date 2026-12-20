module Fluid.Interactive where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Int as Int
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Nullable (Nullable, toMaybe)
import Data.Set as Set
import Data.String (Pattern(..), Replacement(..), replaceAll, split, stripPrefix, trim)
import DepGraph (DepGraph)
import Effect (Effect)
import Effect.Aff (Aff, bracket)
import Effect.Class (liftEffect)
import Effect.Class.Console (log)
import Path (Vertex(..))
import Promise.Aff (Promise, toAffE)
import Trace as Tr
import Trace.Explain (ExplanationState, contractCalleeBody, contractVertex, expandCalleeBody, expandVertex)
import Util (MayFail, (×))
import Val (Val)

foreign import data Terminal :: Type
foreign import openTerminal :: Effect Terminal
foreign import closeTerminal :: Terminal -> Effect Unit
foreign import readLineImpl :: Terminal -> Effect (Promise (Nullable String))

readLine :: Terminal -> Aff (Maybe String)
readLine terminal = toMaybe <$> toAffE (readLineImpl terminal)

data SessionCommand = Quit | Toggle Vertex

parseCommand :: String -> MayFail SessionCommand
parseCommand line = case Array.uncons words of
   Just { head: "quit", tail: [] } -> Right Quit
   Just { head: "toggle", tail: args } -> case args of
      [ id ] -> Toggle <$> parseVertex id
      _ -> Left "Usage: toggle #ID"
   _ -> Left "Unknown command. Use toggle #ID or quit."
   where
   words = Array.filter (_ /= "") (split (Pattern " ") (replaceAll (Pattern "\t") (Replacement " ") line))

   parseVertex id = case Int.fromString (fromMaybe id (stripPrefix (Pattern "#") id)) of
      Just n | n >= 0 -> Right (Vertex n)
      _ -> Left ("Invalid vertex ID: " <> id)

runSession
   :: forall s
    . DepGraph Val s
   -> ExplanationState
   -> (DepGraph Val s -> ExplanationState -> { root :: Tr.TraceRef, output :: String })
   -> Aff Unit
runSession g initialState render = bracket (liftEffect openTerminal) (liftEffect <<< closeTerminal) \terminal ->
   redraw terminal initialState
   where
   redraw terminal state = do
      let view = render g state
      log (view.output <> "\n")
      prompt terminal state view.root

   prompt terminal state root = do
      input <- readLine terminal
      case trim <$> input of
         Nothing -> pure unit
         Just "" -> prompt terminal state root
         Just line -> case parseCommand line of
            Left err -> log err *> prompt terminal state root
            Right Quit -> pure unit
            Right (Toggle vertex) -> toggle terminal state root vertex

   toggle terminal state root vertex = do
      let isRoot = case root of
            Tr.ValueRef (rootVertex × _) -> rootVertex == vertex
            Tr.StmtRef _ -> false --currently statement roots are not supported
      if isRoot then do
         log ("Root #" <> show vertex <> " is already open.")
         prompt terminal state root
      else
         case Map.lookup vertex g.traces of
            Just (Tr.StmtTrace _) -> toggleBody terminal state root vertex
            _ -> toggleValue terminal state root vertex

   toggleBody terminal state root vertex =
      let change = if Set.member vertex state.openedCallees then contractCalleeBody else expandCalleeBody
      in case change g state vertex of
         Left err -> log err *> prompt terminal state root
         Right next -> redraw terminal next

   toggleValue terminal state root vertex =
      let
         wasVisible = Set.member vertex state.visible
         change = if Set.member vertex state.visible then contractVertex else expandVertex
      in case change g state vertex of
         Left err -> do
            log err
            prompt terminal state root
         Right next -> do
            log ("Marked #" <> show vertex <> (if wasVisible then " as non-visible" else " as visible"))
            redraw terminal next
