module DGamma.L2R22SelectedObservations

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18NativePassage
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R21AlignedBarrier
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R19IndexedCore
import Data.DPair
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
import DGamma.L2R6Anchors
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List.Quantifiers
import Data.Vect
import Decidable.Equality.Core
import Prelude.Num
import DGamma.L2R19PhaseStructure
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

%default total
%unbound_implicits off

||| Observe an unrelated installed fiber across an arbitrary actual native
||| edge using a DIFFERENT lawful lookup dictionary. Exchange the observed
||| lookup results, not the dictionary or the transition proof.
export
0 foreignLookupSeenAcrossNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (observer : DecEq name) -> (wanted : name) -> (step : Transition before afterState) ->
  (0 foreign : Not (wanted = actionOwner (transitionAction step))) ->
  lookupFiber {name} {key} {value} {world} {error} @{observer} wanted (registry afterState) =
  lookupFiber {name} {key} {value} {world} {error} @{observer} wanted (registry before)
foreignLookupSeenAcrossNative {name} {key} {world} {error} {value} {before} {afterState}
  observer wanted (Fired ne ke action tag checked) foreign =
  trans (lookupFiberDecEqCoherent observer ne wanted (registry afterState))
    (trans (childForeignLookupFrame ne ke wanted {before} {afterState} action tag checked foreign)
      (lookupFiberDecEqCoherent ne observer wanted (registry before)))

||| Beyond the old PAIR-aligned class: for every selected native Root4
||| passage, the new first edge may use arbitrary checked dictionaries.
||| The shared old cut and the unrelated Child2 lookup still persist.
export
0 arbitrarySelectedChild2Lookup : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selected : transitionAction (passageNewRoot passage) = OInsert 4 Root (anchorComponent True)) ->
  lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 2 (registry (passageNewMiddle passage)) =
    Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0)))
arbitrarySelectedChild2Lookup passage atSelectedBirth selected =
  trans (foreignLookupSeenAcrossNative (fst fixtureDictionaries) 2 (passageNewRoot passage) distinct)
    (trans (cong (\source => lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 2 (registry source)) (advancedSelectedCutState passage atSelectedBirth)) Refl)
  where
    0 distinct : Not (the Nat 2 = actionOwner (transitionAction (passageNewRoot passage)))
    distinct eq = no (trans eq (cong actionOwner selected))
      where
        0 no : Not (the Nat 2 = 4)
        no Refl impossible

||| The actual displaced edge is a key release for Root5 on every such
||| native passage. This is a local observation, not a phase contradiction
||| without the separate whole-prefix and alternative-schedule arguments.
export
0 arbitrarySelectedReleaseBit : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selectedRoot : passageRoot passage = 4) ->
  (0 selectedComponent : passageComponent passage = anchorComponent True) ->
  ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False)
    (passageNewMiddle passage) (transitionAction (passageNewCross passage)) = True
arbitrarySelectedReleaseBit passage atSelectedBirth selectedRoot selectedComponent =
  rewrite trans (passageNewCrossAction passage) (fst (advancedRoot4Crossing passage atSelectedBirth selectedRoot selectedComponent)) in
  rewrite arbitrarySelectedChild2Lookup passage atSelectedBirth inserted in Refl
  where
    0 inserted : transitionAction (passageNewRoot passage) = OInsert 4 Root (anchorComponent True)
    inserted = trans (passageNewRootAction passage)
      (trans (cong (\root => OInsert root Root (passageComponent passage)) selectedRoot) (cong (OInsert 4 Root) selectedComponent))

||| Chronological birth catalog over the actual indexed chain. Its interface
||| does not consume, compare, or reconstruct Fired dictionaries.
public export
0 checkedChainCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Nat -> Transitions first last -> List (RootCatalogEntry name key world error value)
checkedChainCatalog offset NoTransitions = []
checkedChainCatalog offset (MoreTransitions step rest) =
  rootCatalogStep offset (transitionAction step) (checkedChainCatalog (S offset) rest)

||| Catalog observations do not depend on availability snapshot assembly:
||| a consumer may use the literal chain even when a reifier is opaque.
export
0 catalogFromExactChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (offset : Nat) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  scanRootCatalog offset trail = checkedChainCatalog offset trace
catalogFromExactChain offset (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
catalogFromExactChain offset (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest tail) =
  cong (rootCatalogStep offset action) (catalogFromExactChain (S offset) tail)

||| Bounded release observations inspect the actual source and action of an
||| indexed step. They do not execute the transition again.
public export
0 nativeReleaseWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  DecEq name -> DecEq key -> Component key value world error -> (offset, budget : Nat) -> Transitions first last -> List Nat
nativeReleaseWindow nameEq keyEq comp offset Z trace = []
nativeReleaseWindow nameEq keyEq comp offset (S budget) NoTransitions = []
nativeReleaseWindow {first} nameEq keyEq comp offset (S budget) (MoreTransitions step rest) =
  if ownChildReleaseStep nameEq keyEq comp first (transitionAction step)
    then offset :: nativeReleaseWindow nameEq keyEq comp (S offset) budget rest
    else nativeReleaseWindow nameEq keyEq comp (S offset) budget rest

||| A window contained in the actual common prefix cannot observe any of the
||| replacement suffix, regardless of the native dictionaries in that suffix.
export
0 releaseWindowOnPre : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, last : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (comp : Component key value world error) -> (offset, budget : Nat) ->
  (pre : Transitions first boundary) -> (post : Transitions boundary last) ->
  (0 beforeCut : LTE budget (transitionCount pre)) ->
  nativeReleaseWindow nameEq keyEq comp offset budget (appendTransitions pre post) = nativeReleaseWindow nameEq keyEq comp offset budget pre
releaseWindowOnPre nameEq keyEq comp offset Z pre post beforeCut = Refl
releaseWindowOnPre nameEq keyEq comp offset (S budget) NoTransitions post beforeCut = absurd beforeCut
releaseWindowOnPre {first} nameEq keyEq comp offset (S budget) (MoreTransitions edge rest) post (LTESucc beforeTail) =
  observed (ownChildReleaseStep nameEq keyEq comp first (transitionAction edge)) Refl
  where
    0 observed : (seen : Bool) -> (0 exact : ownChildReleaseStep nameEq keyEq comp first (transitionAction edge) = seen) ->
      nativeReleaseWindow nameEq keyEq comp offset (S budget) (appendTransitions (MoreTransitions edge rest) post) =
      nativeReleaseWindow nameEq keyEq comp offset (S budget) (MoreTransitions edge rest)
    observed False exact = rewrite exact in releaseWindowOnPre nameEq keyEq comp (S offset) budget rest post beforeTail
    observed True exact = rewrite exact in cong (offset ::) (releaseWindowOnPre nameEq keyEq comp (S offset) budget rest post beforeTail)

||| Prefix-release lists from the arbitrary selected passage's actual old
||| split. They do not compare or constrain the new pair dictionaries.
export
0 actualSelectedPrefixReleases : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5 (passagePrefix passage) = [3],
   nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 5 (passagePrefix passage) = [])
actualSelectedPrefixReleases passage atSelectedBirth =
  (trans (recover (anchorComponent True)) Refl, trans (recover (anchorComponent False)) Refl)
  where
    0 recover : (component : Component Bool (\key => Unit) Unit String) ->
      nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) component 0 5 (passagePrefix passage) =
      nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) component 0 5 (fst root5Advanced)
    recover component = trans (sym (releaseWindowOnPre (fst fixtureDictionaries) (snd fixtureDictionaries) component 0 5
      (passagePrefix passage) (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage)))
      (replace {p = LTE 5} (sym (cong pred atSelectedBirth)) reflexive)))
      (cong (nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) component 0 5) (passageOldSplit passage))
