module App.LoadFigureGraph where

import Prelude

import App.Fig (drawWhenLoaded, figure)
import App.Fig.Graph (decodeFigGraph)
import Data.Argonaut.Parser (jsonParser)
import Effect (Effect)
import File (File(..), loadFileFromPath)
import Util (orElse, orThrow)

loadFigureGraph :: String -> String -> Effect Unit
loadFigureGraph divId file = drawWhenLoaded divId $
   loadFileFromPath (File file) >>= orElse ("File not found: " <> file)
      >>= (jsonParser >=> decodeFigGraph) >>> orThrow
      <#> figure
