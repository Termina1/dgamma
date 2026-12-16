module DGamma.L2R26RawSource

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.Effects
import DGamma.L2R7Classifier
import DGamma.L2R24CompactFront
import DGamma.L2R26WordBirth
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R11WordInventory
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrail
import DGamma.L2R19PrefixFixtures
import DGamma.L2R19Root5Passage
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R11ClassifierSquare
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import Prelude.Num
import Decidable.Equality.Core
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import Data.Fin
import Data.List.Quantifiers
import DGamma.L2R25AnchorInitialization
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The initial state is literally empty and valid under the actual readers.
export
0 rawOriginValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (initializerState 0) = True
rawOriginValid = Refl

public export
0 ownRawInitializer : Transitions (initializerState 0) (anchorState 0)
ownRawInitializer = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (OInsert 0 Root (smallComponent False)) OInsertTag rawInitRoot)
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 3 (ChildOf 0) (smallComponent False)) OInsertTag rawInitChild3)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 2 (ChildOf 0) (anchorComponent False)) OInsertTag rawInitChild2)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert 1 (ChildOf 0) (anchorComponent True)) OInsertTag rawInitChild1) NoTransitions)))

||| This is the same physical four-edge initializer: the equality below
||| is of the literal indices, not of independently produced registries.
public export
0 checkedWholeRawTrace : Transitions (initializerState 0) (root5EarlyState True)
checkedWholeRawTrace = appendTransitions ownRawInitializer (fst root5Advanced)

||| Whole availability built from the immutable real chain, not a replay.
public export
0 checkedWholeRawTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) checkedWholeRawTrace
checkedWholeRawTrail = nativeTrailOfChain checkedWholeRawTrace

||| Observed two acceptance bits along the from-empty path, computed over
||| our native reifier of the exact R25 prefix and original R24 frontier.
export
0 rawSourceBits : scanFrontDisposition (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail 0 False checkedWholeRawTrail = (True, True)
rawSourceBits = Refl

||| Direct side test at the actual thirteen-edge source prefix, not at a
||| shifted seed-only scan. The unanchored Root0 does not require a phase.
export
0 wholeRawPhaseAdmission : prefixPhasesCheck (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail checkedWholeRawTrail = True
wholeRawPhaseAdmission = Refl

||| Structural phases of every genuinely forced catalog root on the whole
||| raw source. The unchanged generic producer reads actual native cuts.
export
0 rawOriginPhases : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 checkedWholeRawTrail)) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail entry
rawOriginPhases = prefixTestsProduceForcedFamily (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail checkedWholeRawTrail
  NoTransitions Refl wholeRawPhaseAdmission

||| Actual chosen Root4 is key-forced at physical 10. Its measure is read
||| from the full old scalar operator, including the new initial Root0.
export
0 rawSelectedRoot4 :
  (Elem (MkRootCatalogEntry 10 4 (anchorComponent True)) (scanRootCatalog 0 checkedWholeRawTrail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail 10,
   rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail 10 = 2)
rawSelectedRoot4 = (There Here, KeyForces {ordinal = 10} (There Here) Refl, Refl)

||| Every earlier member of this actual catalog has old distance zero.
||| The only earlier entry, Root0, has no anchor (even without forcedness).
export
0 rawEarlierPlaced : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 checkedWholeRawTrail)) -> (0 earlier : LT (catalogOrdinal entry) 10) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail (catalogOrdinal entry)) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail (catalogOrdinal entry) = 0
rawEarlierPlaced _ Here earlier forced = Refl
rawEarlierPlaced _ (There Here) earlier forced = absurd (succNotLTEpred earlier)
rawEarlierPlaced _ (There (There Here)) earlier forced = absurd (succNotLTEpred (lteSuccLeft earlier))
rawEarlierPlaced _ (There (There (There later))) earlier forced = absurd later

||| Root0's real earlier entry is not in the least forced closure.
export
0 rawRoot0Unforced : Not (ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail 0)
rawRoot0Unforced forced = absurd (classifyForcedComplete (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrail
  (MkRootCatalogEntry 0 0 (smallComponent False)) False Refl forced)
