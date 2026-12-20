module App.LoadFigureGraph where

import Prelude

import App.Fig (drawFig)
import App.Fig.Graph (decodeFigGraph)
import Data.Argonaut.Parser (jsonParser)
import Effect (Effect)
import File (File(..), loadFileFromPath)
import Util (orElse, orThrow)

loadFigureGraph :: String -> String -> Effect Unit
loadFigureGraph divId file = drawFig divId $
   loadFileFromPath (File file) >>= orElse ("File not found: " <> file)
      >>= (jsonParser >=> decodeFigGraph) >>> orThrow
