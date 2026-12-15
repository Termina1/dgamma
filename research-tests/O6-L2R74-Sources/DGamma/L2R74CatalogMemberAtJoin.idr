module DGamma.L2R74CatalogMemberAtJoin

import Data.DPair
import Data.List
import Data.List.Elem
import DGamma.L2R23GroupRanks

%default total
%unbound_implicits off

||| Membership at the actual join and its exact rank prefix. The proof
||| follows the declared split; it does not search for an equal payload.
export
0 catalogMemberAtJoin : {item : Type} -> (prior, later : List item) -> (selected : item) ->
  (member : Elem selected (prior ++ selected :: later) ** earlierInCatalog member = prior)
catalogMemberAtJoin [] later selected = (Here ** Refl)
catalogMemberAtJoin (x :: xs) later selected = case catalogMemberAtJoin xs later selected of
  (member ** exact) => (There member ** cong (x ::) exact)
