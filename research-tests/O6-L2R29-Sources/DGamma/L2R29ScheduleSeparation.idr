module DGamma.L2R29ScheduleSeparation

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R28ExactWords
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalObservations
import DGamma.L2R29Projection
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Despite matching external inputs and pointwise end registry, the R28
||| B-then-A schedule is not reachable by the old root-only slide relation.
||| The distinguishing projection retains the different internal order.
export
0 oldSlidesCannotReachRegroupedSchedule : Not (DistanceIteration
  (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail (controlScheduleTrail True))
oldSlidesCannotReachRegroupedSchedule it = absurd (injective (fst (consInjective
  (trans (sym origin) (trans (cong removals (fst (oldIterationPreservesBothOrders it))) target)))))
  where
    removalNames : List (Action Nat Bool (\key => Unit) Unit String) -> List Nat
    removalNames [] = []
    removalNames (ORemove child :: later) = child :: removalNames later
    removalNames (_ :: later) = removalNames later
    removals : List (Action Nat Bool (\key => Unit) Unit String) -> List Nat
    removals = removalNames . filter (not . isNativeRootBirth)
    0 origin : removals (nativeActionWord registeredTrail) = [1, 2]
    origin = trans (cong removals registeredLabelsExact) Refl
    0 target : removals (nativeActionWord (controlScheduleTrail True)) = [2, 1]
    target = trans (cong removals (snd controlScheduleWords)) Refl
