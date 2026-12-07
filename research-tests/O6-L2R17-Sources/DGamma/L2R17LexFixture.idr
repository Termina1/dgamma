module DGamma.L2R17LexFixture

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.Num
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexNative
import Data.DPair
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable

%default total
%unbound_implicits off

||| Try the second root4 hoist, this time past Remove2. The root order is
||| unchanged; successful native execution does not imply phase legality.
public export
hoistedAnchor :
  (finalState : SystemState Nat Bool (\key => Unit) Unit String **
    (trace : Transitions (anchorState 0) finalState **
      DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace))
hoistedAnchor = runNativeAvailability (fst fixtureDictionaries) (snd fixtureDictionaries)
  (anchorState 0)
  [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2,
   OInsert 4 Root (anchorComponent True), ORemove 2, ORetire 3,
   OInsert 5 Root (anchorComponent False)]

||| The evaluator actually reached all nine edges. At the two physical cuts
||| the real root birth breaks owner history before the still-owned release.
public export
0 hoistedAnchorNativeShape :
  (transitionCount (fst (snd hoistedAnchor)) = 9,
   Data.List.take 2 (Data.List.drop 5 (phaseEvents (fst fixtureDictionaries)
     (researchAvailability (snd (snd hoistedAnchor))))) = [(Nothing, False), (Just 0, False)])
hoistedAnchorNativeShape = (Refl, Refl)

||| Observe the hoisted vector through its list view: its computed count
||| need not also normalize at every dependent equality elaboration site.
public export
0 hoistedLexData :
  toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor)))) = [1, 1]
hoistedLexData = Refl

||| Root5's authentic release moves from 5 to 6. The root4 insertion then
||| separates Remove2 from the only earlier actor0 lifecycle. This is native
||| scanner failure, not a theorem that every structural phase is impossible.
public export
0 hoistedAnchorPhaseObservation :
  (phaseReleaseCheck (fst fixtureDictionaries) 0 0 5 False
    (phaseEvents (fst fixtureDictionaries) (researchAvailability (anchorTrail True))),
   phaseReleaseCheck (fst fixtureDictionaries) 0 0 6 False
    (phaseEvents (fst fixtureDictionaries) (researchAvailability (snd (snd hoistedAnchor)))),
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor))) 8,
   phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor)))) = (True, False, Just 7, False)
hoistedAnchorPhaseObservation = Refl

||| Old and first-crossed vectors can rise at a later coordinate. Comparing
||| their list views still computes every coordinate from the actual trail.
public export
0 anchorLexBeforeAndCrossed :
  (toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries)
      (researchAvailability (anchorTrail False))),
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries)
      (researchAvailability (anchorTrail True)))) = ([3, 0], [2, 1])
anchorLexBeforeAndCrossed = Refl

||| Numeric first step from the classified Retire crossing, and the next
||| numeric descent paired with its concrete rejection by the phase guard.
||| No PhaseIterationResult, endpoint or move-existence proof follows here.
public export
0 anchorLexCandidateSeparation :
  (LexVectorIteration [3, 0] [2, 1], ExternalLexDecrease [1, 1] [2, 1],
   phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor))) = True -> Void)
anchorLexCandidateSeparation =
  (LexVectorMove (ExternalEarlierLess (LTESucc (LTESucc (LTESucc LTEZero)))) (LexVectorDone [2, 1]),
   ExternalEarlierLess (LTESucc (LTESucc LTEZero)),
   \accepted => absurd (trans
      (sym (cong (\observed => snd (snd (snd observed))) hoistedAnchorPhaseObservation)) accepted))

||| All coordinates in the anchor comparisons refer to the same actual
||| external birth order. This does not claim the full external relation.
public export
0 anchorLexCatalogOrder :
  (map catalogRoot (scanRootCatalog 0 (researchAvailability (anchorTrail False))),
   map catalogRoot (scanRootCatalog 0 (researchAvailability (anchorTrail True))),
   map catalogRoot (scanRootCatalog 0 (researchAvailability (snd (snd hoistedAnchor))))) =
  ([4, 5], [4, 5], [4, 5])
anchorLexCatalogOrder = Refl
