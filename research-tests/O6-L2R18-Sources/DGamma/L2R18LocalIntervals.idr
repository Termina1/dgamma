module DGamma.L2R18LocalIntervals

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
import DGamma.L2R6Phase
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R9OrdinalScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R14PhaseRelease
import DGamma.L2R15PhaseActor
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16AnchorSegments
import DGamma.L2R16ProductionBridge
import DGamma.L2R17PhaseInterval
import DGamma.L2R18ForcedPhases
import DGamma.L2R18NativePassage
import DGamma.L2R18AnchorPassage
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce a local interval using ONLY the native release scan and owner's
||| accepted history in this trail. No later root or global phase is needed.
export
0 localIntervalFromReleaseScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (actor : name) -> (component : Component key value world error) -> (ordinal : Nat) ->
  (0 member : Elem ordinal (releaseOrdinalScan nameEq keyEq component trail)) ->
  (0 observed : head' (drop ordinal (phaseEvents nameEq trail)) = Just (Just actor, False)) ->
  (0 accepted : phaseReleaseCheck nameEq actor 0 ordinal False (phaseEvents nameEq trail) = True) ->
  NativePhaseInterval name key world error value nameEq actor component trace ordinal
localIntervalFromReleaseScan {name} {key} {world} {error} {value} {trace} nameEq keyEq trail actor component ordinal member observed accepted =
  case phaseReleaseAtOrdinal nameEq keyEq component trail ordinal member of
    ((authentic ** release) ** exact) =>
      replace {p = \selected => NativePhaseInterval name key world error value nameEq selected component trace ordinal}
        (sym (phaseReleaseActorIdentity nameEq trail authentic actor component release ordinal False exact observed))
        (intervalAtAcceptedOrdinal nameEq trail authentic component ordinal release exact
          (replace {p = \selected => phaseReleaseCheck nameEq selected 0 ordinal False (phaseEvents nameEq trail) = True}
            (phaseReleaseActorIdentity nameEq trail authentic actor component release ordinal False exact observed) accepted))

||| Change only the continuation following an interval. Keep the same native
||| core, ownership, life and release objects, before/after states, and ordinals.
export
0 appendAfterNativeInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  {trace : Transitions first middle} -> {extended : Transitions first finalState} ->
  {nameEq : DecEq name} -> {actor : name} -> {component : Component key value world error} -> {ordinal : Nat} ->
  (suffix : Transitions middle finalState) -> (0 joined : appendTransitions trace suffix = extended) ->
  NativePhaseInterval name key world error value nameEq actor component trace ordinal ->
  NativePhaseInterval name key world error value nameEq actor component extended ordinal
appendAfterNativeInterval suffix joined
  (MkNativePhaseInterval start end outer core afterCore split owned action life lifecycle owner release earlier count endpoint ordinal) =
  MkNativePhaseInterval start end outer core (appendTransitions afterCore suffix)
    (trans (cong (appendTransitions outer) (sym (appendTransitionsAssociative core afterCore suffix)))
      (trans (sym (appendTransitionsAssociative outer (appendTransitions core afterCore) suffix))
        (trans (cong (\segment => appendTransitions segment suffix) split) joined)))
    owned action life lifecycle owner release earlier count endpoint ordinal

||| Both releases are produced wholly in the common six-edge prefix. The
||| selection does not inspect the order of Retire3 and Insert4 at all.
export
0 anchorSharedReleaseInterval : (firstRoot : Bool) ->
  NativePhaseInterval Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    0 (anchorComponent firstRoot) (passagePrefix anchorPrimitivePassage) (if firstRoot then 3 else 5)
anchorSharedReleaseInterval True = localIntervalFromReleaseScan (fst fixtureDictionaries) (snd fixtureDictionaries)
  (anchorSegment 0) 0 (anchorComponent True) 3 Here Refl Refl
anchorSharedReleaseInterval False = localIntervalFromReleaseScan (fst fixtureDictionaries) (snd fixtureDictionaries)
  (anchorSegment 0) 0 (anchorComponent False) 5 Here Refl Refl

||| Both roots keep their physically unchanged owned interval. Attach the
||| appropriate continuation, then use the real maximal anchor and seed
||| equations at the new catalog positions. This never borrows anchorPhase.
export
0 anchorPhaseFromCommonPrefix : (crossed, firstRoot : Bool) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (anchorTrail crossed))
    (MkRootCatalogEntry (if firstRoot then (if crossed then 6 else 7) else 8)
      (if firstRoot then 4 else 5) (anchorComponent firstRoot))
anchorPhaseFromCommonPrefix False True = assemblePhaseAtAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail False)) (MkRootCatalogEntry 7 4 (anchorComponent True))
  (MkRootCatalogEntry 7 4 (anchorComponent True)) 4 Here Refl Refl (lteReflectsLTE 4 7 Refl) Refl 0
  (appendAfterNativeInterval (MoreTransitions (passageOldCross anchorPrimitivePassage)
    (MoreTransitions (passageOldRoot anchorPrimitivePassage) (passageOldTail anchorPrimitivePassage)))
    (passageOldSplit anchorPrimitivePassage) (anchorSharedReleaseInterval True))
anchorPhaseFromCommonPrefix False False = assemblePhaseAtAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail False)) (MkRootCatalogEntry 8 5 (anchorComponent False))
  (MkRootCatalogEntry 8 5 (anchorComponent False)) 6 (There Here) Refl Refl (lteReflectsLTE 6 8 Refl) Refl 0
  (appendAfterNativeInterval (MoreTransitions (passageOldCross anchorPrimitivePassage)
    (MoreTransitions (passageOldRoot anchorPrimitivePassage) (passageOldTail anchorPrimitivePassage)))
    (passageOldSplit anchorPrimitivePassage) (anchorSharedReleaseInterval False))
anchorPhaseFromCommonPrefix True True = assemblePhaseAtAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail True)) (MkRootCatalogEntry 6 4 (anchorComponent True))
  (MkRootCatalogEntry 6 4 (anchorComponent True)) 4 Here Refl Refl (lteReflectsLTE 4 6 Refl) Refl 0
  (appendAfterNativeInterval (MoreTransitions (passageNewRoot anchorPrimitivePassage)
    (MoreTransitions (passageNewCross anchorPrimitivePassage) (passageNewTail anchorPrimitivePassage)))
    (passageNewSplit anchorPrimitivePassage) (anchorSharedReleaseInterval True))
anchorPhaseFromCommonPrefix True False = assemblePhaseAtAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail True)) (MkRootCatalogEntry 8 5 (anchorComponent False))
  (MkRootCatalogEntry 8 5 (anchorComponent False)) 6 (There Here) Refl Refl (lteReflectsLTE 6 8 Refl) Refl 0
  (appendAfterNativeInterval (MoreTransitions (passageNewRoot anchorPrimitivePassage)
    (MoreTransitions (passageNewCross anchorPrimitivePassage) (passageNewTail anchorPrimitivePassage)))
    (passageNewSplit anchorPrimitivePassage) (anchorSharedReleaseInterval False))

||| Cover the ENTIRE actual catalog on both sides. Neither the moved root
||| alone nor a mere scan equation supplies this local phase preservation.
export
0 anchorAllLocalPhases : (crossed : Bool) ->
  All (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (anchorTrail crossed)))
    (scanRootCatalog 0 (researchAvailability (anchorTrail crossed)))
anchorAllLocalPhases False = [anchorPhaseFromCommonPrefix False True, anchorPhaseFromCommonPrefix False False]
anchorAllLocalPhases True = [anchorPhaseFromCommonPrefix True True, anchorPhaseFromCommonPrefix True False]
