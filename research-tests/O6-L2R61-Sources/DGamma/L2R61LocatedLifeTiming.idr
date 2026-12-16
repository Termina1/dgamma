module DGamma.L2R61LocatedLifeTiming

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R61BeginAtLifeCut
import DGamma.L2R61FinishAtLifeCut
import DGamma.L2R61PrependLocatedActionCount

%default total
%unbound_implicits off

||| Produce both oriented occurrences on the reached full tape. Counts
||| belong to the actual prefix and the exact native local cut, rather
||| than to a catalog entry's base anchor.
export
0 locatedLifeTiming : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, mid, last : SystemState name key value world error} -> {tail : Transitions mid last} ->
  (past : Transitions first mid) -> (cut : PhysicalLifeCut ne ke actor tail) ->
  (start : LocatedActionOccurrence (LBegin actor) (appendTransitions past tail) **
   finish : LocatedActionOccurrence (LAdvance actor) (appendTransitions past tail) **
    (locatedActionOrdinal start = transitionCount past + transitionCount (lifeBefore cut),
     locatedActionOrdinal finish = S (locatedActionOrdinal start)))
locatedLifeTiming past cut = case beginAtLifeCut cut of
  (opened ** starts) => case finishAtLifeCut cut of
    (closed ** finishes) => case prependLocatedActionCount past opened of
      (began ** beganOffset) => case prependLocatedActionCount past closed of
        (through ** finishedOffset) => (began ** through **
          (trans beganOffset (cong (transitionCount past +) starts),
           trans finishedOffset (trans (cong (transitionCount past +) finishes)
             (trans (sym (plusSuccRightSucc (transitionCount past) (transitionCount (lifeBefore cut))))
               (cong S (sym (trans beganOffset (cong (transitionCount past +) starts))))))))
