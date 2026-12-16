module DGamma.L2R105RootSlotInside

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R103RootBirthAt

%default total
%unbound_implicits off

||| An actual located Root is strictly inside the physical tape. Thus a
||| successful trial is impossible when the tested slot reaches the count.
export
0 rootSlotInside : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} -> {0 tape : Transitions start end} -> {0 slot : Nat} ->
  (hit : RootBirthAt tape slot) -> LT slot (transitionCount tape)
rootSlotInside {tape} hit =
  replace {p = \n => LTE n (transitionCount tape)} (cong S (rootAtSlot hit))
    (replace {p = LT (locatedActionOrdinal (rootOccurrence hit))} physicalCount
      (replace {p = LT (locatedActionOrdinal (rootOccurrence hit))}
        (plusSuccRightSucc (locatedActionOrdinal (rootOccurrence hit))
          (transitionCount (afterActionOccurrence (rootOccurrence hit))))
        (LTESucc (lteAddRight (locatedActionOrdinal (rootOccurrence hit))))))
  where
    0 physicalCount : locatedActionOrdinal (rootOccurrence hit) +
      S (transitionCount (afterActionOccurrence (rootOccurrence hit))) = transitionCount tape
    physicalCount = trans (sym (releaseAppendCount (beforeActionOccurrence (rootOccurrence hit))
      (MoreTransitions (locatedTransition (rootOccurrence hit)) (afterActionOccurrence (rootOccurrence hit)))))
      (cong transitionCount (actionOccurrenceDecomposition (rootOccurrence hit)))
