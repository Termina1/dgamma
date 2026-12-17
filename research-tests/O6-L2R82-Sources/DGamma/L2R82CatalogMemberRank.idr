module DGamma.L2R82CatalogMemberRank

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| Decode the occurrence selected by the membership proof, not another
||| matching name or even another equal row.
export
0 catalogMemberRank : {row : Type} -> (rows : List row) -> (item : row) ->
  (0 member : Elem item rows) -> (slot : Nat ** head' (drop slot rows) = Just item)
catalogMemberRank (_ :: xs) item Here = (0 ** Refl)
catalogMemberRank (_ :: xs) item (There member) = case catalogMemberRank xs item member of
  (slot ** exact) => (S slot ** exact)
