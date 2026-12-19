module App.View.Util.Colours where

import Prelude

import App.View.Util.D3 (colorScale)
import Control.Alt ((<|>))
import Data.Array (all, elemIndex, filter, find, length)
import Data.Foldable (notElem)
import Data.Int (fromStringAs, hexadecimal)
import Data.Maybe (Maybe(..), isJust)
import Data.String (drop, take)
import Data.String.CodeUnits (singleton, toCharArray)
import Data.Tuple (fst, snd)
import Util (type (×), (×), definitely', error)

data Colours
   = Pastel1
   | PlotColours (Array (String × String))

-- Colour of each plot, in the order of the plot names
plotColours :: Colours -> Array String -> Array String
plotColours Pastel1 names = names <#> \name -> colorScale "schemePastel1" (definitely' (elemIndex name names))
plotColours (PlotColours colours) names = case problem of
   Just message -> error message
   Nothing -> names <#> \name -> definitely' (snd <$> find (fst >>> (_ == name)) colours)
   where
   named = fst <$> colours

   problem :: Maybe String
   problem =
      (find (_ `notElem` names) named <#> \name -> "PlotColours has a colour for plot " <> name <> ", which is not a plot of the chart")
         <|> (find (\n -> length (filter (_ == n) named) > 1) named <#> \name -> "PlotColours has more than one colour for plot " <> name)
         <|> (find (_ `notElem` named) names <#> \name -> "PlotColours has no colour for plot " <> name)
         <|>
            ( find (not <<< isRGB <<< snd) colours <#> \(name × colour) ->
                 "PlotColours has colour " <> colour <> " for plot " <> name <> ", which is not of the form #rrggbb"
            )

-- Hexadecimal notation, as required for darkening a colour on selection
isRGB :: String -> Boolean
isRGB colour = take 1 colour == "#" && length digits == 6 && all (singleton >>> fromStringAs hexadecimal >>> isJust) digits
   where
   digits = toCharArray (drop 1 colour)
