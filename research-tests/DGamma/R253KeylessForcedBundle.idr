module DGamma.R253KeylessForcedBundle

import DGamma.Calculus
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List.Elem

%default total
%unbound_implicits off

||| An attached wrapper seeded with no earlier roots has no first edge
||| in R45: a first release requires a key, a barrier/control a prior root.
||| The wrapper itself need not be absent from the grammar observation.
public export
0 r253KeylessForcedBundle :
  {actor : Nat} -> {first, coreEnd, final : SystemState Nat R45Key R45Value Unit String} ->
  {core : Transitions first coreEnd} -> {tail : Transitions coreEnd final} ->
  OrderedForcedRootBundle r45NameEq actor core [] tail -> transitionCount tail = Z
r253KeylessForcedBundle ForcedBundleEnd = Refl
r253KeylessForcedBundle (ForcedBundleInsert _ _ _ _ _ (KeyReleased release) _) = void (keyless (sharedProvision release))
  where
    0 keyless : R45Key -> Void
    keyless key impossible
r253KeylessForcedBundle (ForcedBundleInsert _ _ _ _ _ (EarlierForcedRoot member) _) = void (uninhabited member)
r253KeylessForcedBundle (ForcedBundleRetire _ _ _ _ member _ _ _ _) = void (uninhabited member)
r253KeylessForcedBundle (ForcedBundleRemove _ _ _ _ member _ _ _ _) = void (uninhabited member)
