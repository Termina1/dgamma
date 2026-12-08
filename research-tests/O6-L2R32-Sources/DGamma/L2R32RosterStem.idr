module DGamma.L2R32RosterStem

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30ThreeReleased
import DGamma.L2R31QuietPrefix
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic licensed common stem, ending after both Retires but
||| BEFORE either sibling Remove. Includes genuine parent Begin/Iter/Finish.
public export
0 licensedRosterStem : OpenBeforeSiblingReleases Nat Bool Unit String (\k => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (registeredState 0) (controlScheduleState False 1)
licensedRosterStem = MkOpenBeforeSiblingReleases (registeredState 1) (registeredState 2)
  (MoreTransitions (registeredEdge 0) NoTransitions) (MkBeginStep Refl) p2
  (NoLifecycleByStep (registeredEdge 0) NoTransitions (\life => void (absurd life)) NoLifecycleByEnd)
  owned (EarlierLifeThere (registeredEdge 2) (EarlierLifeHere (registeredEdge 3) p4 Refl Refl)) installed
  where
    0 p7 : Transitions (registeredState 7) (controlScheduleState False 1)
    p7 = MoreTransitions (controlScheduleEdge False 0) NoTransitions
    0 p6 : Transitions (registeredState 6) (controlScheduleState False 1)
    p6 = MoreTransitions (registeredEdge 6) p7
    0 p5 : Transitions (registeredState 5) (controlScheduleState False 1)
    p5 = MoreTransitions (registeredEdge 5) p6
    0 p4 : Transitions (registeredState 4) (controlScheduleState False 1)
    p4 = MoreTransitions (registeredEdge 4) p5
    0 p3 : Transitions (registeredState 3) (controlScheduleState False 1)
    p3 = MoreTransitions (registeredEdge 3) p4
    0 p2 : Transitions (registeredState 2) (controlScheduleState False 1)
    p2 = MoreTransitions (registeredEdge 2) p3
    0 owned : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 0 p2
    owned = ExtendedYieldedRegistrationStep (registeredEdge 2) p3 Refl
      (ExtendedLifecycleStep (registeredEdge 3) p4 Refl Refl
        (ExtendedYieldedRegistrationStep (registeredEdge 4) p5 Refl
          (ExtendedLifecycleStep (registeredEdge 5) p6 Refl Refl
            (ExtendedChildRetireStep (registeredEdge 6) p7 1 (freshFiber (anchorComponent True) (ChildOf 0)) Refl Refl Refl
              (ExtendedChildRetireStep (controlScheduleEdge False 0) NoTransitions 2
                (freshFiber (anchorComponent False) (ChildOf 0)) Refl Refl Refl ExtendedLifecycleEnd)))))
    0 installed : InstalledTrace Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 p2
    installed = InstalledStep (registeredAction 2) OInsertTag Refl p3 Refl
      (InstalledStep (registeredAction 3) LIterTag Refl p4 Refl
        (InstalledStep (registeredAction 4) OInsertTag Refl p5 Refl
          (InstalledStep (registeredAction 5) LFinishTag Refl p6 Refl
            (InstalledStep (registeredAction 6) ORetireTag Refl p7 Refl
              (InstalledStep (ORetire 2) ORetireTag Refl NoTransitions Refl (InstalledEnd Refl))))))

||| Native finite scan at the actual licensed roster cut, not the stronger
||| R31 no-Remove condition on the prefix through just before last A.
export
0 licensedBeforeRosterQuiet : All (\a => nonRemoveLabel a = True) (chainWord prefixThroughSiblingRetirements)
licensedBeforeRosterQuiet = Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: []
