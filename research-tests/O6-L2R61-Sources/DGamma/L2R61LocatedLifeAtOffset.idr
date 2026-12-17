module DGamma.L2R61LocatedLifeAtOffset

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R61LocatedLifeTiming

%default total
%unbound_implicits off

||| Read back both global positions from the actual prefix and a
||| separately proved local physical cut length.
export
0 locatedLifeAtOffset : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, mid, last : SystemState name key value world error} -> {tail : Transitions mid last} ->
  (past : Transitions first mid) -> (cut : PhysicalLifeCut ne ke actor tail) ->
  {0 base, offset : Nat} -> (0 pastCount : transitionCount past = base) ->
  (0 cutCount : transitionCount (lifeBefore cut) = offset) ->
  (start : LocatedActionOccurrence (LBegin actor) (appendTransitions past tail) **
   finish : LocatedActionOccurrence (LAdvance actor) (appendTransitions past tail) **
    (locatedActionOrdinal start = base + offset, locatedActionOrdinal finish = S (base + offset)))
locatedLifeAtOffset past cut pastCount cutCount = case locatedLifeTiming past cut of
  (start ** finish ** (starts, ends)) => (start ** finish **
    (trans starts (cong2 (+) pastCount cutCount), trans ends (cong S (trans starts (cong2 (+) pastCount cutCount)))))
