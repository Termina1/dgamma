module DGamma.L2R19PrefixPhases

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
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R7ObservedAny
import DGamma.L2R7Classifier
import DGamma.L2R9OrdinalScan
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R13PhaseEntry
import DGamma.L2R13ForcedAnchor
import DGamma.L2R14PhaseRelease
import DGamma.L2R14PhaseSeed
import DGamma.L2R15PhaseActor
import DGamma.L2R17PhaseInterval
import DGamma.L2R18ForcedPhases
import DGamma.L2R18LocalIntervals
import DGamma.L2R18NativePassage
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Lift an owned interval in an exact unchanged prefix into a reached
||| continuation. Catalog/anchor facts refer to the real destination trail;
||| no destination phase or successful destination phase scan is an input.
export
0 phaseFromPreservedPrefixInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, last : SystemState name key value world error} ->
  {pre : Transitions first boundary} -> {trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (suffix : Transitions boundary last) -> (0 split : appendTransitions pre suffix = trace) ->
  (entry, seed : RootCatalogEntry name key world error value) -> (slot : Nat) -> (actor : name) ->
  (0 member : Elem seed (scanRootCatalog 0 trail)) ->
  (0 earlier : LTE (catalogOrdinal seed) (catalogOrdinal entry)) ->
  (0 forced : keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed) = True) ->
  (0 anchor : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just (S slot)) ->
  (0 beforeBirth : LTE (S slot) (catalogOrdinal entry)) ->
  NativePhaseInterval name key world error value nameEq actor (catalogComponent seed) pre slot ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
phaseFromPreservedPrefixInterval nameEq keyEq trail suffix split entry seed slot actor member earlier forced anchor beforeBirth interval =
  certify (appendAfterNativeInterval suffix split interval)
  where
    0 certify : (preserved : NativePhaseInterval name key world error value nameEq actor (catalogComponent seed) trace slot) ->
      ForcedRootPhase name key world error value nameEq keyEq trail entry
    certify preserved = MkForcedRootPhase seed member earlier forced actor (intervalStart preserved) (intervalEnd preserved)
      (intervalPrefix preserved) (intervalCore preserved) (intervalSuffix preserved)
      (intervalOwned preserved) (intervalSplit preserved) (intervalRelease preserved)
      (lifeAction preserved) (intervalLife preserved) True (intervalIsLife preserved) Refl (intervalLifeActor preserved)
      (intervalLifeStrictlyBefore preserved) (intervalReleaseLastCount preserved)
      (trans anchor (cong Just (sym (intervalExclusiveOrdinal preserved))))
      (replace {p = \end => LTE end (catalogOrdinal entry)}
        (sym (trans (cong (transitionCount (intervalPrefix preserved) +) (intervalReleaseLastCount preserved))
          (intervalExclusiveOrdinal preserved))) beforeBirth)

||| Only the actual common prefix is inspected for contiguous owner/life
||| history. The suffix cannot supply the event or repair a lost interval.
public export
prefixHistoryCheck : {name : Type} -> DecEq name -> Nat -> List (Maybe name, Bool) -> Bool
prefixHistoryCheck nameEq slot events = maybe False
  (\event => maybe False (\actor => phaseReleaseCheck nameEq actor 0 slot False events) (fst event))
  (head' (drop slot events))

||| Check a candidate seed against the actual target catalog/ordinal, but
||| locate the release strictly within the shared prefix. Unlike the full
||| scanner, this refuses any selected release beyond the physical cut.
public export
prefixSeedCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, boundary, last : SystemState name key value world error} ->
  {0 pre : Transitions first boundary} -> {0 trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (entry, seed : RootCatalogEntry name key world error value) -> (slot : Nat) -> Bool
prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot =
  (lte (catalogOrdinal seed) (catalogOrdinal entry) && keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed)) &&
  (elemDec slot (releaseOrdinalScan nameEq keyEq (catalogComponent seed) prefixTrail) &&
    prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail))

||| The observed phase maximum selects precisely the physical ending slot;
||| an unanchored root requires no interval, and a zero exclusive cut fails.
public export
prefixEntryCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, boundary, last : SystemState name key value world error} ->
  {0 pre : Transitions first boundary} -> {0 trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (entry : RootCatalogEntry name key world error value) -> Maybe Nat -> Bool
prefixEntryCheck nameEq keyEq prefixTrail trail entry Nothing = True
prefixEntryCheck nameEq keyEq prefixTrail trail entry (Just Z) = False
prefixEntryCheck nameEq keyEq prefixTrail trail entry (Just (S slot)) =
  lte (S slot) (catalogOrdinal entry) && any
    (\seed => prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot) (scanRootCatalog 0 trail)

||| A finite per-catalog test, not a phase family or a destination
||| phaseScanOk premise. It can be run on each side of an exact passage.
public export
prefixPhasesCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, boundary, last : SystemState name key value world error} ->
  {0 pre : Transitions first boundary} -> {0 trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) -> Bool
prefixPhasesCheck nameEq keyEq prefixTrail trail = all
  (\entry => prefixEntryCheck nameEq keyEq prefixTrail trail entry (anchorOf nameEq keyEq trail (catalogOrdinal entry)))
  (scanRootCatalog 0 trail)

||| Decode the prefix release and its actor from actual prefix observations.
||| Align the source-aware event with the AttachedRelease whose lookup and
||| ChildOf witness refer to precisely the same native Remove edge.
export
0 intervalFromPrefixTests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary : SystemState name key value world error} -> {pre : Transitions first boundary} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (component : Component key value world error) -> (slot : Nat) ->
  (0 releaseBit : elemDec slot (releaseOrdinalScan nameEq keyEq component prefixTrail) = True) ->
  (0 historyBit : prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail) = True) ->
  (actor : name ** NativePhaseInterval name key world error value nameEq actor component pre slot)
intervalFromPrefixTests nameEq keyEq prefixTrail component slot releaseBit historyBit =
  case phaseActorAtEvent nameEq (phaseEvents nameEq prefixTrail) slot
    (head' (drop slot (phaseEvents nameEq prefixTrail))) Refl historyBit of
    (actor ** (flag ** (event, history))) =>
      case phaseReleaseAtOrdinal nameEq keyEq component prefixTrail slot
        (phaseMemberAtDecision (the (DecEq Nat) %search) slot (releaseOrdinalScan nameEq keyEq component prefixTrail)
          (isElem @{the (DecEq Nat) %search} slot (releaseOrdinalScan nameEq keyEq component prefixTrail)) Refl releaseBit) of
        ((authentic ** release) ** ordinal) =>
          (authentic ** intervalAtAcceptedOrdinal nameEq prefixTrail authentic component slot release ordinal
            (replace {p = \selected => phaseReleaseCheck nameEq selected 0 slot False (phaseEvents nameEq prefixTrail) = True}
              (phaseReleaseActorIdentity nameEq prefixTrail authentic actor component release slot flag ordinal event) history))

||| Consume one checked prefix seed. The sealed interval is produced from
||| observations, not presupposed; it keeps its physical release and life.
export
0 phaseFromPrefixHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, last : SystemState name key value world error} ->
  {pre : Transitions first boundary} -> {trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (suffix : Transitions boundary last) -> (0 split : appendTransitions pre suffix = trace) ->
  (entry : RootCatalogEntry name key world error value) -> (slot : Nat) ->
  (0 anchor : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just (S slot)) ->
  (0 beforeBirth : LTE (S slot) (catalogOrdinal entry)) ->
  AnyHit (\seed => prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot) (scanRootCatalog 0 trail) ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
phaseFromPrefixHit nameEq keyEq prefixTrail trail suffix split entry slot anchor beforeBirth
  (MkAnyHit seed member accepted) =
  case intervalFromPrefixTests nameEq keyEq prefixTrail (catalogComponent seed) slot
    (boolAndLeft (elemDec slot (releaseOrdinalScan nameEq keyEq (catalogComponent seed) prefixTrail))
      (prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail)) releaseBits)
    (boolAndRight (elemDec slot (releaseOrdinalScan nameEq keyEq (catalogComponent seed) prefixTrail))
      (prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail)) releaseBits) of
    (actor ** interval) => phaseFromPreservedPrefixInterval nameEq keyEq trail suffix split entry seed slot actor member
      (lteReflectsLTE (catalogOrdinal seed) (catalogOrdinal entry)
        (boolAndLeft (lte (catalogOrdinal seed) (catalogOrdinal entry))
          (keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed)) seedBits))
      (boolAndRight (lte (catalogOrdinal seed) (catalogOrdinal entry))
        (keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed)) seedBits)
      anchor beforeBirth interval
  where
    0 seedBits : lte (catalogOrdinal seed) (catalogOrdinal entry) &&
      keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed) = True
    seedBits = boolAndLeft
      (lte (catalogOrdinal seed) (catalogOrdinal entry) && keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed))
      (elemDec slot (releaseOrdinalScan nameEq keyEq (catalogComponent seed) prefixTrail) &&
        prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail)) accepted
    0 releaseBits : elemDec slot (releaseOrdinalScan nameEq keyEq (catalogComponent seed) prefixTrail) &&
      prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail) = True
    releaseBits = boolAndRight
      (lte (catalogOrdinal seed) (catalogOrdinal entry) && keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed))
      (elemDec slot (releaseOrdinalScan nameEq keyEq (catalogComponent seed) prefixTrail) &&
        prefixHistoryCheck nameEq slot (phaseEvents nameEq prefixTrail)) accepted

||| Consume the maximum at its observed concrete Nat constructor. An
||| accepted positive cut produces a seed; no seed choice is supplied.
export
0 phaseFromPrefixAcceptedCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, last : SystemState name key value world error} ->
  {pre : Transitions first boundary} -> {trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (suffix : Transitions boundary last) -> (0 split : appendTransitions pre suffix = trace) ->
  (entry : RootCatalogEntry name key world error value) -> (cut : Nat) ->
  (0 actual : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just cut) ->
  (0 accepted : prefixEntryCheck nameEq keyEq prefixTrail trail entry (Just cut) = True) ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
phaseFromPrefixAcceptedCut nameEq keyEq prefixTrail trail suffix split entry Z actual accepted = absurd accepted
phaseFromPrefixAcceptedCut nameEq keyEq prefixTrail trail suffix split entry (S slot) actual accepted =
  phaseFromPrefixHit nameEq keyEq prefixTrail trail suffix split entry slot actual
    (lteReflectsLTE (S slot) (catalogOrdinal entry)
      (boolAndLeft (lte (S slot) (catalogOrdinal entry))
        (any (\seed => prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot) (scanRootCatalog 0 trail)) accepted))
    (anyHitObserved (\seed => prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot) (scanRootCatalog 0 trail)
      (any (\seed => prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot) (scanRootCatalog 0 trail)) Refl
      (boolAndRight (lte (S slot) (catalogOrdinal entry))
        (any (\seed => prefixSeedCheck nameEq keyEq prefixTrail trail entry seed slot) (scanRootCatalog 0 trail)) accepted))

||| Produce the complete forced-member family from an exact native prefix
||| split and the executable side test. Neither a source nor a destination
||| ForcedRootPhase family nor full-trail phaseScanOk is an input.
public export
0 prefixTestsProduceForcedFamily : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, last : SystemState name key value world error} ->
  {pre : Transitions first boundary} -> {trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (suffix : Transitions boundary last) -> (0 split : appendTransitions pre suffix = trace) ->
  (0 accepted : prefixPhasesCheck nameEq keyEq prefixTrail trail = True) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace nameEq keyEq trail (catalogOrdinal entry)) ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
prefixTestsProduceForcedFamily nameEq keyEq prefixTrail trail suffix split accepted entry member forced =
  case forcedAnchorJust nameEq keyEq trail (catalogOrdinal entry)
    (any (\seed => catalogOrdinal seed <= catalogOrdinal entry &&
      keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed)) (scanRootCatalog 0 trail)) Refl
    (classifyForcedComplete nameEq keyEq trail entry
      (any (\seed => catalogOrdinal seed <= catalogOrdinal entry &&
        keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed)) (scanRootCatalog 0 trail)) Refl forced) of
    (cut ** actual) => phaseFromPrefixAcceptedCut nameEq keyEq prefixTrail trail suffix split entry cut actual
      (replace {p = \seen => prefixEntryCheck nameEq keyEq prefixTrail trail entry seen = True} actual
        (phaseAllMember (\item => prefixEntryCheck nameEq keyEq prefixTrail trail item
          (anchorOf nameEq keyEq trail (catalogOrdinal item))) member accepted))

||| All phases on BOTH reached native orders of an actual passage are
||| outputs. Feed each side its own computed catalog/anchor and the same
||| unchanged reachable prefix. Geometry is not yet a strategy to find edges.
export
0 passagePrefixTestsProduceBothFamilies : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions first oldLast} -> {new : Transitions first newLast} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (passage : NativeRootPassage name key world error value old new) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 oldAccepted : prefixPhasesCheck nameEq keyEq prefixTrail oldTrail = True) ->
  (0 newAccepted : prefixPhasesCheck nameEq keyEq prefixTrail newTrail = True) ->
  (((entry : RootCatalogEntry name key world error value) ->
      (0 member : Elem entry (scanRootCatalog 0 oldTrail)) ->
      (0 forced : ForcedOnTrace nameEq keyEq oldTrail (catalogOrdinal entry)) ->
      ForcedRootPhase name key world error value nameEq keyEq oldTrail entry),
   ((entry : RootCatalogEntry name key world error value) ->
      (0 member : Elem entry (scanRootCatalog 0 newTrail)) ->
      (0 forced : ForcedOnTrace nameEq keyEq newTrail (catalogOrdinal entry)) ->
      ForcedRootPhase name key world error value nameEq keyEq newTrail entry))
passagePrefixTestsProduceBothFamilies nameEq keyEq passage prefixTrail oldTrail newTrail oldAccepted newAccepted =
  (prefixTestsProduceForcedFamily nameEq keyEq prefixTrail oldTrail
    (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage)))
    (passageOldSplit passage) oldAccepted,
   prefixTestsProduceForcedFamily nameEq keyEq prefixTrail newTrail
    (MoreTransitions (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage)))
    (passageNewSplit passage) newAccepted)
