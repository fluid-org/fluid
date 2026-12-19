module App.FigureElement where

import Prelude

import App.Fig.Graph (str)
import App.LoadFigureGraph (loadFigureGraph)
import App.Util (classes)
import App.View.Util.D3 (ElementType(..), create, isEmpty, rootSelect, select, setText)
import Bind ((↦))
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
   figure <- rootSelect ("#" <> divId)
   -- data pane written in page takes precedence
   noPane <- figure # select ("#" <> inputsId divId) >>= isEmpty
   when noPane $ void $ figure # create Div [ classes [ "data-pane" ] ]
      >>= create Div [ "id" ↦ inputsId divId, classes [ "data-pane-column" ] ]
   void $ figure # create Input
      [ "type" ↦ "checkbox", classes [ "toggle-button" ], "title" ↦ "Show data pane" ]
   void $ figure # create Div [ classes [ "fig-loading" ] ] >>= setText "loading figure(s)"
   loadFigureGraph divId graph
   where
   inputsId divId = divId <> "-" <> str.input
