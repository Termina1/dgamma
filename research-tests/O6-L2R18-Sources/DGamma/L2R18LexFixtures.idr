module DGamma.L2R18LexFixtures

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R2SmallExecution
import DGamma.L2R3BarrierStates
import DGamma.L2R3BarrierExecution
import DGamma.L2R3BundlePhaseStates
import DGamma.L2R3BundlePhase
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R6Iteration
import DGamma.L2R6IterationFixtures
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R9OrdinalScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R16AnchorDistance
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexNative
import DGamma.L2R17LexFixture
import DGamma.L2R18ForcedPhases
import DGamma.L2R18NativePassage
import DGamma.L2R18AnchorPassage
import DGamma.L2R18LocalIntervals
import DGamma.L2R18PhaseLexMove
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native Retire3/Insert4 admitted on the scanner-scoped lex domain, but
||| not under the old scalar rule. Both all-phase fields come from the exact
||| unchanged local intervals. Full external orchestration is also proved.
export
0 anchorPhaseLexMove :
  (NativePhaseLexMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (anchorTrail False)) (researchAvailability (anchorTrail True)) [4, 5] [3, 0] [2, 1],
   SameExternalOrchestration (fst fixtureDictionaries) (anchorTrace False) (anchorTrace True))
anchorPhaseLexMove =
  (MkNativePhaseLexMove 4 (Left anchorPrimitivePassage) Refl Refl Refl
    (cong fst anchorLexBeforeAndCrossed) (cong snd anchorLexBeforeAndCrossed)
    (RootLexAt (LTESucc (LTESucc (LTESucc LTEZero)))) anchorPassageEndpoint Refl Refl
    (\entry, member, forced => indexAll member (anchorAllLocalPhases False))
    (\entry, member, forced => indexAll member (anchorAllLocalPhases True)),
   anchorPassageExternal)

||| Two consecutive native moves share the actual middle trail. Root3 drops
||| first; Root4's step preserves the already-zero Root3 coordinate. Each
||| source and target's full forced phase family is produced, not presumed.
export
0 bundleNativePhaseLexTwoSteps :
  (NativePhaseLexMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (bundleBeforeTrail iterationFixtures) (bundleMiddleTrail iterationFixtures) [3, 4] [1, 1] [0, 1],
   NativePhaseLexMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (bundleMiddleTrail iterationFixtures) (bundleAfterTrail iterationFixtures) [3, 4] [0, 1] [0, 0],
   (totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleBeforeTrail iterationFixtures),
    totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleMiddleTrail iterationFixtures),
    totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleAfterTrail iterationFixtures)) = (2, 1, 0))
bundleNativePhaseLexTwoSteps =
  (MkNativePhaseLexMove 3 (Right (firstBundleAdmitted iterationFixtures)) Refl Refl Refl Refl Refl
    (RootLexAt (LTESucc LTEZero)) (moveEndpoints (firstBundleAdmitted iterationFixtures)) Refl Refl
    (produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleBeforeTrail iterationFixtures) Refl)
    (produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleMiddleTrail iterationFixtures) Refl),
   MkNativePhaseLexMove 4 (Right (secondBundleAdmitted iterationFixtures)) Refl Refl Refl Refl Refl
    (RootLexPast (RootLexAt (LTESucc LTEZero))) (moveEndpoints (secondBundleAdmitted iterationFixtures)) Refl Refl
    (produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleMiddleTrail iterationFixtures) Refl)
    (produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleAfterTrail iterationFixtures) Refl),
   Refl)

||| The next Remove2 hoist reaches a native trace and decreases lexically,
||| but it cannot be admitted on this SCANNER-scoped domain (Root5 rejects).
||| This is NOT a structural impossibility result for ForcedRootPhase.
export
0 anchorNextHoistRejected : {count : Nat} -> {roots : Vect count Nat} ->
  {older, newer : Vect count Nat} ->
  NativePhaseLexMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (anchorTrail True)) (researchAvailability (snd (snd hoistedAnchor))) roots older newer -> Void
anchorNextHoistRejected move = snd (snd anchorLexCandidateSeparation) (phaseLexNewScan move)
