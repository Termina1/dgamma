module DGamma.L2R20BarrierProof

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect
import Decidable.Decidable
import Decidable.Equality.Core
import Prelude.EqOrd
import Prelude.Num

import DGamma.L2R19PhaseStructure
import DGamma.L2R20Frontier

import DGamma.L2R20ReleaseBarrier

%default total
%unbound_implicits off

||| The maximum and the two independent key scans come from reached states,
||| including the actual retired child lookup at the new Remove2 source.
export
0 advancedRoot4ReleaseFacts :
  (lookupFiber @{fst fixtureDictionaries} 2 (registry (fst advancedRoot4LocalReplay)) =
      Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))),
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5
      (snd advancedRoot4Diagnostic) = [3],
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7
      (snd advancedRoot4Diagnostic) = [6],
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (snd advancedRoot4Diagnostic) 7 = Just 7)
advancedRoot4ReleaseFacts = (Refl, Refl, Refl, Refl)

||| Root4 at 6 is genuinely the earliest positive catalog entry on T22's
||| frontier; Root5 is already at zero. In the exact alternate native
||| schedule Root5 at 7 is a key seed in its own right, not just a barrier.
export
0 advancedRoot4CatalogAndSeed :
  (map catalogOrdinal (scanRootCatalog 0 (snd root5Advanced)) = [6, 7],
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced)) = [2, 0],
   scanRootCatalog 0 (snd advancedRoot4Diagnostic) =
     [MkRootCatalogEntry 5 4 (anchorComponent True), MkRootCatalogEntry 7 5 (anchorComponent False)],
   keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) (snd advancedRoot4Diagnostic) 7 = True)
advancedRoot4CatalogAndSeed = (Refl, Refl, Refl, Refl)

||| This is the T22-frontier obstruction: a full structural family on its
||| reached adjacent diagnostic destination would have to contain the phase
||| of Root5 at 7. The actual maximum is 7, and the newly seated Root4 at 5
||| interrupts every eligible owned interval ending there. Not scan failure.
export
0 advancedRoot4BreaksPhaseFamily :
  ((entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
    (0 member : Elem entry (scanRootCatalog 0 (snd advancedRoot4Diagnostic))) ->
    (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (snd advancedRoot4Diagnostic) (catalogOrdinal entry)) ->
    ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (snd advancedRoot4Diagnostic) entry) -> Void
advancedRoot4BreaksPhaseFamily phases = phasePenultimateRootContradiction
  (phases (MkRootCatalogEntry 7 5 (anchorComponent False))
    (replace {p = Elem (MkRootCatalogEntry 7 5 (anchorComponent False))} (sym (fst (snd (snd advancedRoot4CatalogAndSeed)))) (There Here))
    (KeyForces
      (replace {p = Elem 7} (sym (cong (map catalogOrdinal) (fst (snd (snd advancedRoot4CatalogAndSeed))))) (There Here))
      (snd (snd (snd advancedRoot4CatalogAndSeed)))))
  5 4 (anchorComponent True) (snd (snd (snd advancedRoot4ReleaseFacts)))
  (snd (advancedRoot4Crossing advancedRoot4DiagnosticPassage Refl Refl Refl))

||| The diagnostic crossing preserves the FULL native external relation.
||| Remove2 is internal at both reached sources; the tail still matches
||| Root5, independently skipping the child3 control in each run.
export
0 advancedRoot4DiagnosticExternal : SameExternalOrchestration (fst fixtureDictionaries)
  (fst root5Advanced) (fst advancedRoot4Diagnostic)
advancedRoot4DiagnosticExternal = nativePassageExternal (fst fixtureDictionaries) 0 advancedRoot4DiagnosticPassage
  (snd advancedPreFive) [Refl, Refl, Refl, Refl, Refl] Refl Refl
  (MatchExternalInput (OInsert 5 Root (anchorComponent False))
    (passageNewRoot root5PrimitivePassage) (MoreTransitions (passageNewCross root5PrimitivePassage) NoTransitions) (RootInsertStep Refl)
    (passageNewRoot root5PrimitivePassage) (MoreTransitions (passageNewCross root5PrimitivePassage) NoTransitions) (RootInsertStep Refl)
    Refl Refl
    (SkipLeftInternal (passageNewCross root5PrimitivePassage) NoTransitions
      (\root => absurd (trans (sym (rootInputHasNoPhaseOwner (fst fixtureDictionaries)
        (passageNewCross root5PrimitivePassage) root)) (Refl {x = Just (the Nat 0)})))
      (SkipRightInternal (passageNewCross root5PrimitivePassage) NoTransitions
        (\root => absurd (trans (sym (rootInputHasNoPhaseOwner (fst fixtureDictionaries)
          (passageNewCross root5PrimitivePassage) root)) (Refl {x = Just (the Nat 0)}))) SameExternalOrchestrationEnd)))
