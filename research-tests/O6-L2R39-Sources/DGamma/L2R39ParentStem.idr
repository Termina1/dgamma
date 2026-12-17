module DGamma.L2R39ParentStem

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut

import DGamma.L2R27Program
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual R34 parent0 core through the two Retires. This is the
||| three-yield licensed prefix: Child3 and the second Iter are retained.
export
0 siblingParentStem : OpenBeforeSiblingReleases Nat Bool Unit String (\k => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (siblingState 0) (siblingState 10)
siblingParentStem = MkOpenBeforeSiblingReleases (siblingState 1) (siblingState 2)
  (MoreTransitions (siblingEdge 0) NoTransitions) (MkBeginStep Refl) tail2
  (NoLifecycleByStep (siblingEdge 0) NoTransitions (\life => absurd life) NoLifecycleByEnd)
  owned (EarlierLifeThere (siblingEdge 2) (EarlierLifeHere (siblingEdge 3) tail4 Refl Refl)) installedCore
  where
    0 tail10 : Transitions (siblingState 10) (siblingState 10)
    tail10 = NoTransitions
    0 tail9 : Transitions (siblingState 9) (siblingState 10)
    tail9 = MoreTransitions (siblingEdge 9) tail10
    0 tail8 : Transitions (siblingState 8) (siblingState 10)
    tail8 = MoreTransitions (siblingEdge 8) tail9
    0 tail7 : Transitions (siblingState 7) (siblingState 10)
    tail7 = MoreTransitions (siblingEdge 7) tail8
    0 tail6 : Transitions (siblingState 6) (siblingState 10)
    tail6 = MoreTransitions (siblingEdge 6) tail7
    0 tail5 : Transitions (siblingState 5) (siblingState 10)
    tail5 = MoreTransitions (siblingEdge 5) tail6
    0 tail4 : Transitions (siblingState 4) (siblingState 10)
    tail4 = MoreTransitions (siblingEdge 4) tail5
    0 tail3 : Transitions (siblingState 3) (siblingState 10)
    tail3 = MoreTransitions (siblingEdge 3) tail4
    0 tail2 : Transitions (siblingState 2) (siblingState 10)
    tail2 = MoreTransitions (siblingEdge 2) tail3
    0 owned : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 0 tail2
    owned = ExtendedYieldedRegistrationStep (siblingEdge 2) tail3 Refl
       (ExtendedLifecycleStep (siblingEdge 3) tail4 Refl Refl
        (ExtendedYieldedRegistrationStep (siblingEdge 4) tail5 Refl
         (ExtendedLifecycleStep (siblingEdge 5) tail6 Refl Refl
          (ExtendedYieldedRegistrationStep (siblingEdge 6) tail7 Refl
           (ExtendedLifecycleStep (siblingEdge 7) tail8 Refl Refl
            (ExtendedChildRetireStep (siblingEdge 8) tail9 1 (freshFiber (anchorComponent True) (ChildOf 0)) Refl Refl Refl
             (ExtendedChildRetireStep (siblingEdge 9) tail10 2 (freshFiber (anchorComponent False) (ChildOf 0)) Refl Refl Refl ExtendedLifecycleEnd)))))))
    0 installedCore : InstalledTrace Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 tail2
    installedCore = InstalledStep (siblingAction 2) OInsertTag Refl tail3 Refl
       (InstalledStep (siblingAction 3) LIterTag Refl tail4 Refl
        (InstalledStep (siblingAction 4) OInsertTag Refl tail5 Refl
         (InstalledStep (siblingAction 5) LIterTag Refl tail6 Refl
          (InstalledStep (siblingAction 6) OInsertTag Refl tail7 Refl
           (InstalledStep (siblingAction 7) LFinishTag Refl tail8 Refl
            (InstalledStep (siblingAction 8) ORetireTag Refl tail9 Refl
             (InstalledStep (siblingAction 9) ORetireTag Refl tail10 Refl (InstalledEnd Refl))))))))

||| This opened body and its actual Begin are a split of siblingPrefix
||| itself. The older two-yield R33 run is not used for conversion.
export
0 parentStemAsPrefix : appendTransitions (priorNative siblingParentStem)
  (MoreTransitions (beginTransition (openedNative siblingParentStem)) (ownerBody siblingParentStem)) = siblingPrefix
parentStemAsPrefix = Refl
