module DGamma.L2R81CatalogCoordinateAtRank

import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Observe the selected coordinate at the length of the common prefix.
||| No equality of suffixes and no name lookup is involved.
export
0 catalogCoordinateAtRank : {row, coordinate : Type} -> (read : row -> coordinate) ->
  (prior : List row) -> (chosen : row) -> (after, entries : List row) -> (0 split : entries = prior ++ chosen :: after) ->
  head' (drop (length prior) (map read entries)) = Just (read chosen)
catalogCoordinateAtRank read prior chosen after entries split = trans (cong (\items => head' (drop (length prior) (map read items))) split) (atJoin prior)
  where
    0 atJoin : (rows : List row) -> head' (drop (length rows) (map read (rows ++ chosen :: after))) = Just (read chosen)
    atJoin [] = Refl
    atJoin (_ :: rest) = atJoin rest
