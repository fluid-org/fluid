module App.FigureElement where

import Prelude

import App.LoadFigureGraph (loadFigureGraph)
import App.Util (classes)
import App.View.Util.D3 (ElementType(..), create, rootSelect, setText)
import Effect (Effect)
import Util (check, orElse)
import Web.DOM.Element (Element, getAttribute, id)

-- Register custom element with given name; run action on each instance added to document
foreign import defineElement :: String -> (Element -> Effect Unit) -> Effect Unit

main :: Effect Unit
main = defineElement "fluid-figure" \element -> do
   divId <- id element
   check (divId /= "") "Id missing from fluid-figure element"
   graph <- getAttribute "graph" element >>= orElse "Graph attribute missing from fluid-figure element"
   void $ rootSelect ("#" <> divId) >>= create Div [ classes [ "fig-loading" ] ] >>= setText "loading figure(s)"
   loadFigureGraph divId graph
