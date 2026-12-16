module DGamma.L2R101EmptyRemoveGuard

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R6ForcedScan
import DGamma.L2R93EmptyChildPayload

%default total
%unbound_implicits off

||| Release scanning reads the row on the actual Remove source. That row
||| need not equal a fixture: its declaration key list is empty.
export
0 emptyRemoveGuard : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (seed, child : Component Bool (\_ => Unit) Unit String) ->
  (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 empty : EmptyChildPayload child) ->
  (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry source) = Just (retireFiber (freshFiber child (ChildOf 2)))) ->
  ownChildReleaseStep ne ke seed source (ORemove 5) = False
emptyRemoveGuard ne ke seed child source empty found =
  trans (cong (foundChildOverlap ke seed) found)
    (cong (any (\key => elemDec @{ke} key (dependencies (componentProvisions seed)))) (noChildDeclarations empty))
