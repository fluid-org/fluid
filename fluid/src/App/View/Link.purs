module Link where

import Prelude hiding (join)

import App.Util (SelStates, Selectable, 𝕊, classes, selectionEventData')
import App.Util.Selector (ObjArg, ViewSelSetter)
import App.View.Text (class Textual, textAttrs)
import App.View.Util (class Viewable, Select, registerMouseListeners)
import App.View.Util.D3 (create, setDatum, setStyles, setText)
import App.View.Util.D3 as D3
import Bind ((↦))
import Data.Foldable (foldr)
import Data.List (List(..), (:))
import Data.Profunctor.Strong (first)
import Data.String (length, take)
import Data.Tuple (uncurry)
import Types.Defs (cLink)
import Effect (Effect)
import Lattice (bot, erase, join)
import Partial.Unsafe (unsafePartial)
import Pretty (prettyP)
import Util ((×))
import Val (BaseVal(..), Val(..))

data Link = Link (Val (SelStates 𝕊)) (Selectable String)

linkContents :: Link -> String
linkContents (Link _ (s × _)) = s

-- Printed value, cut at maximum length
tooltip :: Link -> String
tooltip (Link v _) = if length s > tooltipLength then take tooltipLength s <> "…" else s
   where
   s = prettyP (erase v)

tooltipLength :: Int
tooltipLength = 200

instance Viewable Link Unit where
   isLeaf = const true

   createElement :: Unit -> Link -> D3.Selection -> Effect D3.Selection
   createElement _ link parent = do
      rootElement <- parent # create D3.Text [ classes [ "link" ], "title" ↦ tooltip link ]
      rootElement # setText (linkContents link) >>= setDatum link

   setSelection :: ObjArg -> Unit -> Link -> Select -> D3.Selection -> Effect Unit
   setSelection _ _ link redraw rootElement = do
      rootElement # setStyles (textAttrs link) >>= registerMouseListeners (redraw <<< uncurry selLink <<< selectionEventData')
      where
      selLink :: ViewSelSetter Link
      selLink _ δv = unsafePartial $ case _ of
         (Val α (Obj c ((x1 × v1) : xv2 : Nil))) | c == cLink ->
            first (\v1' -> Val α (Obj c ((x1 × v1') : xv2 : Nil))) (δv v1)

instance Textual Link where
   getText (Link v (s × _)) = s × foldr join bot v
