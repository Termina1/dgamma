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
