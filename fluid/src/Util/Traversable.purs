module Util.Traversable
  (
  )
  where

import Prelude

import Control.Monad.State (evalState, get, put)
import Data.Foldable (length)
import Data.Traversable (class Traversable, traverse)
import Util (error)

replaceAt :: forall t a. Traversable t => Int -> a -> t a -> t a
replaceAt idx replacement targ
   | idx < 0 = error ("replaceAt: negative index " <> show idx)
   | idx >= length targ = error ("replaceAt: index " <> show idx <> " out of range")
   | otherwise = evalState (traverse visit targ) 0
      where
      visit el = do
         i <- get
         put (i + 1)
         pure (if i == idx then replacement else el)
