module DGamma.L2R33ActivationPlacement

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R32PhysicalCuts
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import DGamma.L2R33ActivationLicense
import DGamma.L2R33ActivationObservations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R33AppendedLocations
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The added checked legs contain only life. Therefore an arbitrary root
||| birth in the whole extended run is necessarily in the physical old run.
export
0 oldBirthInActivations : {0 first, cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first cut) -> (ext : LeafActivations cut) ->
  {0 root : Nat} -> {0 comp : Component Bool (\key => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (activationTrace ext))) ->
  NativePrefixLocation past {tail = activationTrace ext} birth
oldBirthInActivations past ext birth = case classifyNativeAppend past (activationTrace ext) birth of
  Left native => native
  Right newer => case nativeLocationInSuffix past (activationTrace ext) birth newer of
    MkNativeSuffixLocation between _ exact => absurd
      (locatedSatisfiesWord (\action => isLifecycleAction action = True) (Refl :: Refl :: Refl :: Refl :: [])
        (MkLocatedActionOccurrence (actionBeforeState birth) (actionAfterState birth) between
          (locatedTransition birth) (afterActionOccurrence birth) (locatedAction birth) exact))

||| A birth in the old prefix is strictly before the first appended edge;
||| the bound counts the actual prefix, selected edge and exact remainder.
export
0 prefixLocationBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 past : Transitions first cut} -> {0 tail : Transitions cut end} ->
  {0 action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action (appendTransitions past tail)) ->
  (location : NativePrefixLocation past {tail = tail} occ) -> LT (locatedActionOrdinal occ) (transitionCount past)
prefixLocationBound occ location = replace {p = LT (locatedActionOrdinal occ)}
  (trans (plusSuccRightSucc (locatedActionOrdinal occ) (transitionCount (untilCut location)))
    (trans (sym (releaseAppendCount (beforeActionOccurrence occ) (MoreTransitions (locatedTransition occ) (untilCut location))))
      (cong transitionCount (prefixDecomposition location))))
  (LTESucc (lteAddRight (locatedActionOrdinal occ)))

||| Both freshness and earliest availability depend on the very same old
||| cut and prefix, not merely on the matching external input or ordinal.
export
0 extendedBirthFacts : {0 first, fromEnd, toEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions first fromEnd} ->
  (past : Transitions first toEnd) -> {0 order : List Nat} ->
  (0 before : DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) fromEnd order original past) ->
  (ext : LeafActivations toEnd) -> {0 root : Nat} -> {0 comp : Component Bool (\k => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (activationTrace ext))) ->
  (DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions past (activationTrace ext)) root comp birth,
   lookupFiber {key = Bool} {value = \k => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} root (registry (actionBeforeState birth)) = Nothing)
extendedBirthFacts past before ext birth = keep (oldBirthInActivations past ext birth)
  where
    0 keep : (native : NativePrefixLocation past {tail = activationTrace ext} birth) ->
      (DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\k => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions past (activationTrace ext)) root comp birth,
       lookupFiber {key = Bool} {value = \k => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} root (registry (actionBeforeState birth)) = Nothing)
    keep native =
      case rootGenerationEarliestAvailable before (prefixLocatedAction birth native) of
        MkEarliestAvailableRootBirth tape available earlier =>
          (MkEarliestAvailableRootBirth tape available earlier, rootGenerationFresh before (prefixLocatedAction birth native))

||| Old life inherits the exact old generation ordinal comparison; every
||| new life is after the physical pivot, hence after every old root birth.
export
0 extendedOwnLifecycle : {0 first, fromEnd, toEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions first fromEnd} ->
  (past : Transitions first toEnd) -> {0 order : List Nat} ->
  (0 before : DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) fromEnd order original past) ->
  (ext : LeafActivations toEnd) -> {0 root : Nat} -> {0 comp : Component Bool (\k => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (activationTrace ext))) ->
  {0 action : Action Nat Bool (\key => Unit) Unit String} ->
  (life : LocatedActionOccurrence action (appendTransitions past (activationTrace ext))) ->
  (0 isLife : isLifecycleAction action = True) -> (0 owned : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal life)
extendedOwnLifecycle past before ext birth life isLife owned =
  case classifyNativeAppend past (activationTrace ext) life of
    Left native => rootGenerationBeforeOwnLifecycle before
      (prefixLocatedAction birth (oldBirthInActivations past ext birth)) (prefixLocatedAction life native) isLife owned
    Right newer => transitive (prefixLocationBound birth (oldBirthInActivations past ext birth)) newer

||| All five frozen placement fields, now relative to the genuine extended
||| original. The child premise is again ruled out by actual final lookups.
export
0 extendedProductionPlacement : {0 toEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions (registeredState 0) toEnd) ->
  (0 before : DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) [0,4,5] registeredRun past) ->
  (extra : LeafActivations toEnd) ->
  DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (activationCut 4) [0,4,5] (appendTransitions registeredRun (activationTrace nativeOriginalActivation))
    (appendTransitions past (activationTrace extra))
extendedProductionPlacement past before extra = DGamma.CP3.MkCanonicalInputPlacement
  (appendActivationsSameInputs (placementExternalInputsSame before) nativeOriginalActivation extra)
  (\birth => fst (extendedBirthFacts past before extra birth))
  (\birth => snd (extendedBirthFacts past before extra birth))
  (\birth, life, lifecycle, owner => extendedOwnLifecycle past before extra birth life lifecycle owner)
  (\n, parent, inOrder, fiber, found, declared => case trans
    (sym (fst (activatedOriginalLookupFacts n fiber found))) declared of Refl impossible)
