module DGamma.L2R81CatalogTailAtMember

import Data.DPair
import Data.List
import Data.List.Elem
import DGamma.L2R23GroupRanks

%default total
%unbound_implicits off

||| Decompose a catalog at this actual occurrence, not at a name search.
export
0 catalogTailAtMember : {item : Type} -> (chosen : item) -> (items : List item) ->
  (0 member : Elem chosen items) -> (after : List item ** items = earlierInCatalog member ++ chosen :: after)
catalogTailAtMember _ (_ :: xs) Here = (xs ** Refl)
catalogTailAtMember chosen (x :: xs) (There later) = case catalogTailAtMember chosen xs later of
  (rest ** exact) => (rest ** cong (x ::) exact)
