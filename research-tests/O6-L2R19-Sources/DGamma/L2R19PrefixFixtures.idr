module DGamma.L2R19PrefixFixtures

import Builtin
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorSquare
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R19Root5Passage
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R8NativeWords
import DGamma.L2R9OrdinalScan
import DGamma.Metatheory
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Num
import Prelude.Types

%default total
%unbound_implicits off

||| Measure the actual native crossing, not a supplied coordinate change.
||| Root4 stays in place, Root5 loses its one positive coordinate, and
||| both real root catalogs keep [4,5]. The earlier coordinate can stay >0.
export
0 root5ObservedProgress :
  (toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (researchAvailability (anchorTrail True))) = [2, 1],
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced)) = [2, 0],
   map catalogRoot (scanRootCatalog 0 (researchAvailability (anchorTrail True))) = [4, 5],
   map catalogRoot (scanRootCatalog 0 (snd root5Advanced)) = [4, 5])
root5ObservedProgress = (Refl, Refl, Refl, Refl)

||| Both actual orders pass the stricter common-prefix test, even though
||| the common prefix itself contains the earlier external Root4.
export
0 root5PrefixAdmission :
  (prefixPhasesCheck (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5SharedPrefix)
    (researchAvailability (anchorTrail True)) = True,
   prefixPhasesCheck (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5SharedPrefix)
    (snd root5Advanced) = True)
root5PrefixAdmission = (Refl, Refl)

||| Even the entire authentic hoisted word as a prefix of itself cannot
||| pass the proposed prefix test. Extending the observed prefix all the
||| way through its real release does not restore the split owner history.
export
0 hoistedPrefixRejected :
  prefixPhasesCheck (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (snd (snd hoistedAnchor))) (researchAvailability (snd (snd hoistedAnchor))) = False
hoistedPrefixRejected = Refl

||| Exercise the new constructive both-side producer on the later root5
||| crossing. These are functions for EVERY forced root of each real word.
export
0 root5AllPhasesFromPrefix :
  (((entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
      (0 member : Elem entry (scanRootCatalog 0 (researchAvailability (anchorTrail True)))) ->
      (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (researchAvailability (anchorTrail True)) (catalogOrdinal entry)) ->
      ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        (researchAvailability (anchorTrail True)) entry),
   ((entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
      (0 member : Elem entry (scanRootCatalog 0 (snd root5Advanced))) ->
      (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (snd root5Advanced) (catalogOrdinal entry)) ->
      ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        (snd root5Advanced) entry))
root5AllPhasesFromPrefix = passagePrefixTestsProduceBothFamilies (fst fixtureDictionaries) (snd fixtureDictionaries)
  root5PrimitivePassage (snd root5SharedPrefix) (researchAvailability (anchorTrail True)) (snd root5Advanced)
  (fst root5PrefixAdmission) (snd root5PrefixAdmission)

||| The authentic traces also satisfy the older full scanner test. These
||| fixture observations are ONLY for the legacy NativePhaseLexMove record;
||| the new all-phase construction above was checked without them.
export
0 root5LegacyScanAdmission :
  (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchAvailability (anchorTrail True)) = True,
   phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) = True)
root5LegacyScanAdmission = (Refl, Refl)

||| A real next native move at the later positive coordinate: [2,1] ->
||| [2,0]. The full external relation is root5PassageExternal; the two
||| entire phase families here are produced by the new prefix test.
export
0 root5PhaseLexMove : NativePhaseLexMove Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (researchAvailability (anchorTrail True)) (snd root5Advanced)
  [4, 5] [2, 1] [2, 0]
root5PhaseLexMove = MkNativePhaseLexMove 5 (Left root5PrimitivePassage) Refl
  (fst (snd (snd root5ObservedProgress))) (snd (snd (snd root5ObservedProgress)))
  (fst root5ObservedProgress) (fst (snd root5ObservedProgress))
  (RootLexPast (RootLexAt (LTESucc LTEZero))) (squareEndpoint root5TerminalSquare)
  (fst root5LegacyScanAdmission) (snd root5LegacyScanAdmission)
  (fst root5AllPhasesFromPrefix) (snd root5AllPhasesFromPrefix)
