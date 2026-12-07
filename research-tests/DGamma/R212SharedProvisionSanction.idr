module DGamma.R212SharedProvisionSanction

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4SupportQuiescence
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.Metatheory
import DGamma.Unified
import DGamma.Section3Example
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R212SharedProvisionTrace
import Data.List
import Data.List.Elem
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
0 r212RightCore : Transitions (r212FixtureState 5) (r212FixtureState 9)
r212RightCore = (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions))))

||| The right block's owned core contains Finish before the removal cut;
||| the actual root stays installed through the child removal.
public export
0 r212RightCoreShape : ActorLifecycleCore (the (DecEq Nat) %search) 0 r212RightCore
r212RightCoreShape = CoreYieldedRegistrationStep (r212EdgeAt (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions))) Refl
  (CoreChildRetireStep (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions)) 1 (freshFiber providerComponent (ChildOf 0)) Refl Refl Refl
    (CoreLifecycleStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions) Refl Refl
      (CoreChildRemoveStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions 1 (retireFiber (freshFiber providerComponent (ChildOf 0))) Refl Refl Refl CoreLifecycleEnd)))

||| Actual shared ServiceA, in both declarations. The located native removal
||| is at the final edge of the selected source core, not a local mock cut.
public export
0 r212OriginalRelease : AttachedRelease Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) 0 r212RightCore providerComponent
r212OriginalRelease = MkAttachedRelease 1 (retireFiber (freshFiber providerComponent (ChildOf 0)))
  (MkLocatedActionOccurrence (r212FixtureState 8) (r212FixtureState 9)
    (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) NoTransitions)))
    (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions Refl Refl)
  Refl Refl ServiceA Here Here

public export
0 r212ForcedTail : Transitions (r212FixtureState 9) (r212FixtureState 12)
r212ForcedTail = (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)))

||| Earlier history is initially empty. The actual root2 phase carries
||| KeyReleased from child1; the later root controls consume root2's entry.
public export
0 r212TailShape : OrderedForcedRootBundle (the (DecEq Nat) %search) 0 r212RightCore [] r212ForcedTail
r212TailShape = ForcedBundleInsert 2 providerComponent (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)) Refl (KeyReleased r212OriginalRelease)
  (ForcedBundleRetire 2 (freshFiber providerComponent Root) (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions) Here Refl Refl Refl
    (ForcedBundleRemove 2 (retireFiber (freshFiber providerComponent Root)) (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions Here Refl Refl Refl ForcedBundleEnd))

||| Local production attachment, not yet a full sanctioned input to T10.
||| Both parts use the same checked native cuts and the same declaration K.
public export
0 r212OriginalAttachment : ActorLifecycleOnly (the (DecEq Nat) %search) 0 (appendTransitions r212RightCore r212ForcedTail)
r212OriginalAttachment = ActorWithForcedRoots r212RightCore r212RightCoreShape r212ForcedTail r212TailShape

||| Literal native ordinals of the same original schedule: the owner Finish
||| is inside the core, before the released child's ORemove and the forced
||| root birth. The first tail does not identify root2 with child1.
public export
0 r212OriginalSharedCutOrdinals :
  (locatedActionOrdinal (releaseOccurrence r212OriginalRelease) = 3,
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 7 r212FixtureTrace = Just (LAdvance 0),
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 8 r212FixtureTrace = Just (ORemove 1),
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 9 r212FixtureTrace = Just (OInsert 2 Root providerComponent))
r212OriginalSharedCutOrdinals = (Refl, Refl, Refl, Refl)

||| Actual early right opening at the left pre-Begin cut. There is no
||| speculative early edge or independence/selector premise in this check.
public export
0 r212OriginalEarlyRight : CheckedEarlyApplication Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r212FixtureState 2) (LBegin 0) LBeginTag
r212OriginalEarlyRight = MkCheckedEarlyApplication _ Refl

||| The native complete right body stays installed, including the forced
||| root controls after the real Finish. This is not a full sanction.
public export
0 r212OriginalRightInstalled : InstalledTrace Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (appendTransitions r212RightCore r212ForcedTail)
r212OriginalRightInstalled =
  InstalledStep (OInsert 1 (ChildOf 0) providerComponent) OInsertTag (r212CheckedAt (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)))))) Refl
  (InstalledStep (ORetire 1) ORetireTag (r212CheckedAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions))))) Refl
  (InstalledStep (LAdvance 0) LFinishTag (r212CheckedAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)))) Refl
  (InstalledStep (ORemove 1) ORemoveTag (r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions))) Refl
  (InstalledStep (OInsert 2 Root providerComponent) OInsertTag (r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)) Refl
  (InstalledStep (ORetire 2) ORetireTag (r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions) Refl
  (InstalledStep (ORemove 2) ORemoveTag (r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions Refl
    (InstalledEnd Refl)))))))

||| True original exclusion: neither the yielded child1 nor the separately
||| forced Root2 is a generated child named4. This says nothing by itself
||| about same-owner guards in a replayed state.
public export
0 r212OriginalRightNoChild4 : NoGeneratedChild 4 (appendTransitions r212RightCore r212ForcedTail)
r212OriginalRightNoChild4 =
  NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)))))) (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions))))) (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)))) (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions))) (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions)) (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (MoreTransitions (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions) (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep (r212EdgeAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions (\parent, component, exact => case exact of Refl impossible)
    NoGeneratedChildEnd))))))
