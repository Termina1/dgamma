module DGamma.L2R20ReleaseBarrier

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

%default total
%unbound_implicits off

||| The five actual edges before Remove2, using the original checked
||| equations at their concrete source/target indices (no replay matching).
public export
0 advancedPreFive :
  (pre : Transitions (anchorState 0) (anchorState 5) **
    DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) pre)
advancedPreFive = pack (appendAvailability
  (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorState 0) (anchorState 1) (anchorState 2)
    (LBegin 0) (LAdvance 0) LBeginTag LFinishTag (aBegin anchorNative) (aFinish anchorNative))
  (appendAvailability
    (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorState 2) (anchorState 3) (anchorState 4)
      (ORetire 1) (ORemove 1) ORetireTag ORemoveTag (aRetire1 anchorNative) (aRemove1 anchorNative))
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (anchorState 4)
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 2) ORetireTag (aRetire2 anchorNative)) NoTransitions
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (anchorState 5)))))
  where
    0 pack : {0 trace : Transitions (anchorState 0) (anchorState 5)} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace ->
      (pre : Transitions (anchorState 0) (anchorState 5) **
        DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) pre)
    pack {trace} trail = (trace ** trail)

||| Diagnostic pair ONLY. The post-pair state is exactly the original
||| Root5 source at cut 7, so this target need not replay the later tail.
public export
0 advancedRoot4LocalReplay :
  (middle : SystemState Nat Bool (\key => Unit) Unit String **
    (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
       (OInsert 4 Root (anchorComponent True)) (anchorState 5) = Just (OInsertTag, middle),
     checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
       (ORemove 2) middle = Just (ORemoveTag, anchorState 10)))
advancedRoot4LocalReplay =
  (MkSystemState () (insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root)
    (registry (anchorState 5)) Refl) ** (Refl, Refl))

||| Exact native target after the forced Root4 crossing, but still keeping
||| the T22 suffix: Root5 THEN Retire3. The final state is literally shared.
public export
0 advancedRoot4Diagnostic :
  (trace : Transitions (anchorState 0) (root5EarlyState True) **
    DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace)
advancedRoot4Diagnostic = pack (appendAvailability (snd advancedPreFive)
  (appendAvailability
    (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries)
      (anchorState 5) (fst advancedRoot4LocalReplay) (anchorState 10)
      (OInsert 4 Root (anchorComponent True)) (ORemove 2) OInsertTag ORemoveTag
      (fst (snd advancedRoot4LocalReplay)) (snd (snd advancedRoot4LocalReplay)))
    (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries)
      (anchorState 10) (root5EarlyState False) (root5EarlyState True)
      (OInsert 5 Root (anchorComponent False)) (ORetire 3) OInsertTag ORetireTag
      (earlyChecked root5TerminalSquare) (laterChecked root5TerminalSquare))))
  where
    0 pack : {0 trace : Transitions (anchorState 0) (root5EarlyState True)} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace ->
      (global : Transitions (anchorState 0) (root5EarlyState True) **
        DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) global)
    pack {trace} trail = (trace ** trail)

||| Authenticate both splits of this diagnostic passage. The exact
||| Root5/Retire3 continuation is used twice, not matched by labels alone.
public export
0 advancedRoot4DiagnosticPassage : NativeRootPassage Nat Bool Unit String (\key => Unit)
  (fst root5Advanced) (fst advancedRoot4Diagnostic)
advancedRoot4DiagnosticPassage = MkNativeRootPassage 4 (anchorComponent True) (ORemove 2)
  (anchorState 5) (anchorState 6) (anchorState 10) (fst advancedRoot4LocalReplay) (anchorState 10)
  (fst advancedPreFive)
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag (aRemove2 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (aEarlyRoot4 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (fst (snd advancedRoot4LocalReplay)))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag (snd (snd advancedRoot4LocalReplay)))
  (fst authenticTail) (fst authenticTail) (snd authenticTail) (snd authenticTail) Refl Refl Refl Refl Refl Refl Refl
  where
    0 pack : {0 tail : Transitions (anchorState 10) (root5EarlyState True)} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) tail ->
      (actual : Transitions (anchorState 10) (root5EarlyState True) **
        DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) actual)
    pack {tail} trail = (tail ** trail)
    0 authenticTail :
      (tail : Transitions (anchorState 10) (root5EarlyState True) **
        DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) tail)
    authenticTail = pack (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries)
      (anchorState 10) (root5EarlyState False) (root5EarlyState True)
      (OInsert 5 Root (anchorComponent False)) (ORetire 3) OInsertTag ORetireTag
      (earlyChecked root5TerminalSquare) (laterChecked root5TerminalSquare))
