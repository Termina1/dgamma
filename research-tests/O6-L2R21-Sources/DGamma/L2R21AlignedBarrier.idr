module DGamma.L2R21AlignedBarrier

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

import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireNormalize

import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R18HistoryCut
import DGamma.L2R20RetireFixture
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R21Terminal


import DGamma.L2R7PlacedCoverage
import DGamma.L2R5CurrentCut

import DGamma.L2R20Frontier
import DGamma.L2R20ReleaseBarrier
import DGamma.L2R19PhaseStructure
import DGamma.CP5L2R1ChildRelocation

%default total
%unbound_implicits off

||| Explicitly aligned class: the same literal five-edge historical prefix
||| and the two native alternate rules under the fixture dictionaries. The
||| reached suffix is arbitrary indexed execution, not the old diagnostic.
||| Its labels are fixed by the selected native passage, not its states.
public export
record AlignedSelectedRoot4 (last : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkAlignedSelectedRoot4
  movedSource, crossedEnd : SystemState Nat Bool (\key => Unit) Unit String
  0 movedCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 4 Root (anchorComponent True)) (anchorState 5) = Just (OInsertTag, movedSource)
  0 crossedCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORemove 2) movedSource = Just (ORemoveTag, crossedEnd)
  alignedSuffix : Transitions crossedEnd last
  alignedSuffixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) alignedSuffix
  0 alignedTailLabels : nativeActionWord alignedSuffixTrail = [OInsert 5 Root (anchorComponent False), ORetire 3]

||| Reify the candidate's actual native split. The first five edges stay
||| literal, while the two checked local moves and entire new suffix are
||| supplied by the actual reached inhabitant.
public export
0 selectedAlignedTarget : {last : SystemState Nat Bool (\key => Unit) Unit String} -> AlignedSelectedRoot4 last ->
  (trace : Transitions (anchorState 0) last ** DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace)
selectedAlignedTarget candidate = pack (appendAvailability (snd advancedPreFive)
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (anchorState 5)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (movedCheck candidate))
    _ (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (movedSource candidate)
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag (crossedCheck candidate))
      (alignedSuffix candidate) (alignedSuffixTrail candidate))))
  where
    0 pack : {0 trace : Transitions (anchorState 0) last} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace ->
      (word : Transitions (anchorState 0) last ** DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) word)
    pack {trace} trail = (trace ** trail)

||| Every member of the scoped class really is a native passage from the
||| advanced frontier. Reuse only the known OLD decomposition; the entire
||| replacement pair and suffix in this record belong to this candidate.
public export
0 selectedAlignedPassage : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) (fst (selectedAlignedTarget candidate))
selectedAlignedPassage candidate = MkNativeRootPassage 4 (anchorComponent True) (ORemove 2)
  (anchorState 5) (anchorState 6) (anchorState 10) (movedSource candidate) (crossedEnd candidate)
  (fst advancedPreFive) (passageOldCross advancedRoot4DiagnosticPassage) (passageOldRoot advancedRoot4DiagnosticPassage)
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (movedCheck candidate))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag (crossedCheck candidate))
  (passageOldTail advancedRoot4DiagnosticPassage) (alignedSuffix candidate)
  (passageOldTailTrail advancedRoot4DiagnosticPassage) (alignedSuffixTrail candidate)
  Refl Refl Refl Refl Refl Refl (sym (alignedTailLabels candidate))

||| The moved Root4 cannot change child2 at the actual source of Remove2.
||| This uses the candidate's native check, not the diagnostic target state.
public export
0 selectedReleaseSourceLookup : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    @{fst fixtureDictionaries} 2 (registry (movedSource candidate)) =
      Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0)))
selectedReleaseSourceLookup candidate = trans
  (childForeignLookupFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 {before = anchorState 5} {afterState = movedSource candidate} (OInsert 4 Root (anchorComponent True))
    OInsertTag (movedCheck candidate) (\same => case same of Refl impossible)) Refl

||| The suffix labels determine its catalog and absence of release, without
||| comparing either native suffix's states, tag dictionaries or trace.
export
0 selectedAlignedSuffixScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, child : name) -> (born : Component key value world error) ->
  {first, last : SystemState name key value world error} -> {suffix : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (0 actual : nativeActionWord trail = [OInsert root Root born, ORetire child]) ->
  (component : Component key value world error) -> (offset, bound : Nat) ->
  (scanRootCatalog offset trail = [MkRootCatalogEntry offset root born],
   scanReleaseOrdinals nameEq keyEq component offset bound trail = [])
selectedAlignedSuffixScans nameEq keyEq root child born (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) actual _ _ _ = absurd actual
selectedAlignedSuffixScans {name} {key} {world} {error} {value} nameEq keyEq root child born (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest tail)
  actual component offset bound =
  case fst (consInjective actual) of
    Refl => case oneRetirement tail (snd (consInjective actual)) component (S offset) bound of
      (catalog, releases) =>
        (cong (MkRootCatalogEntry offset root born ::) catalog,
         rewrite andFalseFalse (offset < bound) in releases)
  where
    0 emptyScan : {before, end : SystemState name key value world error} -> {trace : Transitions before end} ->
      (t : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
      (0 empty : nativeActionWord t = []) -> (comp : Component key value world error) -> (ofs, limit : Nat) ->
      (scanRootCatalog ofs t = [], scanReleaseOrdinals nameEq keyEq comp ofs limit t = [])
    emptyScan (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) _ comp ofs limit = (Refl, Refl)
    emptyScan (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep _ (Fired _ _ _ _ _) _ _) empty _ _ _ = absurd empty
    0 oneRetirement : {before, end : SystemState name key value world error} -> {trace : Transitions before end} ->
      (t : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
      (0 word : nativeActionWord t = [ORetire child]) -> (comp : Component key value world error) -> (ofs, limit : Nat) ->
      (scanRootCatalog ofs t = [], scanReleaseOrdinals nameEq keyEq comp ofs limit t = [])
    oneRetirement (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) word _ _ _ = absurd word
    oneRetirement (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep _ (Fired _ _ action _ _) _ t) word comp ofs limit =
      case fst (consInjective word) of
        Refl => case emptyScan t (snd (consInjective word)) comp (S ofs) limit of
          (catalog, releases) => (catalog, rewrite andFalseFalse (ofs < limit) in releases)

||| Native source-local key extraction for the displaced Remove2. No state
||| from the fixed diagnostic is equated to an arbitrary reached state.
export
0 selectedReleaseObserved : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False)
    (movedSource candidate) (ORemove 2) = True
selectedReleaseObserved candidate = rewrite selectedReleaseSourceLookup candidate in Refl

||| Compute the entire catalog and both relevant release lists for any
||| candidate, without a destination trace-equality or endpoint premise.
public export
0 selectedAlignedScans : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  (scanRootCatalog 0 (snd (selectedAlignedTarget candidate)) =
      [MkRootCatalogEntry 5 4 (anchorComponent True), MkRootCatalogEntry 7 5 (anchorComponent False)],
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5
      (snd (selectedAlignedTarget candidate)) = [3],
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7
      (snd (selectedAlignedTarget candidate)) = [6])
selectedAlignedScans {last} candidate =
  (trans (fst trueScan) (cong (MkRootCatalogEntry 5 4 (anchorComponent True) ::) (fst trueSuffix)),
   trans (snd trueScan) (cong (3 ::) (snd trueSuffix)),
   trans (snd falseScan) (rewrite selectedReleaseObserved candidate in cong (6 ::) (snd falseSuffix)))
  where
    0 moved : Transition (anchorState 5) (movedSource candidate)
    moved = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (movedCheck candidate)
    0 displaced : Transition (movedSource candidate) (crossedEnd candidate)
    displaced = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag (crossedCheck candidate)
    0 reached : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit)
      (MoreTransitions moved (MoreTransitions displaced (alignedSuffix candidate)))
    reached = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (anchorState 5) moved _
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (movedSource candidate) displaced _ (alignedSuffixTrail candidate))
    0 trueScan : (scanRootCatalog 0 (snd (selectedAlignedTarget candidate)) = scanRootCatalog 5 reached,
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5
        (snd (selectedAlignedTarget candidate)) =
        3 :: scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 5 5 reached)
    trueScan = retireNativeScanAppend (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5 (snd advancedPreFive) reached
    0 falseScan : (scanRootCatalog 0 (snd (selectedAlignedTarget candidate)) = scanRootCatalog 5 reached,
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7
        (snd (selectedAlignedTarget candidate)) =
        scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 5 7 reached)
    falseScan = retireNativeScanAppend (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 (snd advancedPreFive) reached
    0 trueSuffix : (scanRootCatalog 7 (alignedSuffixTrail candidate) = [MkRootCatalogEntry 7 5 (anchorComponent False)],
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 7 5 (alignedSuffixTrail candidate) = [])
    trueSuffix = selectedAlignedSuffixScans (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 (anchorComponent False)
      (alignedSuffixTrail candidate) (alignedTailLabels candidate) (anchorComponent True) 7 5
    0 falseSuffix : (scanRootCatalog 7 (alignedSuffixTrail candidate) = [MkRootCatalogEntry 7 5 (anchorComponent False)],
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 7 7 (alignedSuffixTrail candidate) = [])
    falseSuffix = selectedAlignedSuffixScans (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 (anchorComponent False)
      (alignedSuffixTrail candidate) (alignedTailLabels candidate) (anchorComponent False) 7 7

||| Numeric/source-aware evidence for this class, independently of any
||| proposed phase family. Root5 is itself key-forced, with maximum 7.
public export
0 selectedAlignedMaximum : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (snd (selectedAlignedTarget candidate)) 7 = Just 7,
   keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) (snd (selectedAlignedTarget candidate)) 7 = True)
selectedAlignedMaximum candidate = case selectedAlignedScans candidate of
  (catalog, leftRelease, rightRelease) => observed (snd (selectedAlignedTarget candidate)) catalog leftRelease rightRelease
  where
    0 observed : {start, end : SystemState Nat Bool (\key => Unit) Unit String} -> {t : Transitions start end} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) t) ->
      (0 cat : scanRootCatalog 0 trail = [MkRootCatalogEntry 5 4 (anchorComponent True), MkRootCatalogEntry 7 5 (anchorComponent False)]) ->
      (0 l : scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5 trail = [3]) ->
      (0 r : scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail = [6]) ->
      (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 7 = Just 7,
       keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 7 = True)
    observed trail cat l r =
      (rewrite cat in rewrite l in rewrite r in Refl, rewrite cat in rewrite r in Refl)

||| Exclude a structural interval at the actually selected Root5 entry.
||| It would need a strict earlier lifecycle and release at 6, which puts
||| the real root at 5 inside the owned core. This theorem takes one phase,
||| not an unrestricted admitted-move premise or a global family oracle.
public export
0 selectedAlignedRoot5Impossible : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (snd (selectedAlignedTarget candidate)) (MkRootCatalogEntry 7 5 (anchorComponent False)) -> Void
selectedAlignedRoot5Impossible candidate phase =
  phasePenultimateRootContradiction phase 5 4 (anchorComponent True)
    (fst (selectedAlignedMaximum candidate)) (snd (advancedRoot4Crossing (selectedAlignedPassage candidate) Refl Refl Refl))

||| The known R20 diagnostic inhabits the scope, but it is NOT used for
||| the conditional computations about any candidate's replacement states.
public export
0 alignedDiagnosticExample : AlignedSelectedRoot4 (root5EarlyState True)
alignedDiagnosticExample = MkAlignedSelectedRoot4 (fst advancedRoot4LocalReplay) (anchorState 10)
  (fst (snd advancedRoot4LocalReplay)) (snd (snd advancedRoot4LocalReplay))
  (passageNewTail advancedRoot4DiagnosticPassage) (passageNewTailTrail advancedRoot4DiagnosticPassage) Refl

||| The excluded interval is demanded at a genuinely key-forced entry,
||| not at a fictitious root name or an unseeded scalar position.
public export
0 selectedAlignedRoot5Seed : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (candidate : AlignedSelectedRoot4 last) ->
  ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (snd (selectedAlignedTarget candidate)) 7
selectedAlignedRoot5Seed candidate = KeyForces {ordinal = 7}
  (replace {p = Elem 7} (sym (cong (map catalogOrdinal) (fst (selectedAlignedScans candidate)))) (There Here))
  (snd (selectedAlignedMaximum candidate))

||| Read a state cut of the same native spine, including its endpoint.
||| No operations are re-executed and no dictionary is substituted.
export
0 selectedStateAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> Nat -> Transitions first last -> Maybe (SystemState name key value world error)
selectedStateAtCut {first} Z _ = Just first
selectedStateAtCut (S slot) NoTransitions = Nothing
selectedStateAtCut (S slot) (MoreTransitions _ rest) = selectedStateAtCut slot rest

||| The cut at the physical end of a chosen native prefix reads that exact
||| intermediate state, independent of the suffix.
export
0 selectedStateAtAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, last : SystemState name key value world error} ->
  (before : Transitions first boundary) -> (after : Transitions boundary last) ->
  selectedStateAtCut (transitionCount before) (appendTransitions before after) = Just boundary
selectedStateAtAppend NoTransitions after = Refl
selectedStateAtAppend (MoreTransitions _ rest) after = selectedStateAtAppend rest after

||| Even for an arbitrary selected passage, its shared source at cut 5 is
||| known literally from the OLD split. This does not align its new Fired
||| dictionaries or establish the prefix's exact indexed history proof.
public export
0 advancedSelectedCutState : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) -> passageSource passage = anchorState 5
advancedSelectedCutState passage atSelectedBirth = justInjective
  (trans (sym (selectedStateAtAppend (passagePrefix passage)
    (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage)))))
    (trans (cong (selectedStateAtCut (transitionCount (passagePrefix passage))) (passageOldSplit passage))
      (trans (cong (\slot => selectedStateAtCut slot (fst root5Advanced)) (cong pred atSelectedBirth)) Refl)))
