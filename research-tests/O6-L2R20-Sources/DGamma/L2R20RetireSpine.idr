module DGamma.L2R20RetireSpine

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6Iteration
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Honest source domain: a finite snoc run of physical checked child Retires
||| owned by one actor foreign to the selected root. The index is the actual
||| native trace, and the count is independent of saturating rootDistance.
public export
data RetireSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> name -> name -> Nat ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  RetireEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    (state : SystemState name key value world error) -> RetireSpine nameEq keyEq root owner 0 (NoTransitions {state})
  RetireSnoc : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} -> {n : Nat} ->
    {first, cut, last : SystemState name key value world error} -> {pre : Transitions first cut} ->
    (earlier : RetireSpine nameEq keyEq root owner n pre) ->
    (latest : ForeignRetire name key world error value nameEq keyEq root owner cut last) ->
    RetireSpine nameEq keyEq root owner (S n) (appendTransitions pre (MoreTransitions (foreignRetireEdge latest) NoTransitions))

||| Reify indexed source snapshots without rerunning the evaluator.
public export
0 retireSpineTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {first, last : SystemState name key value world error} -> {n : Nat} -> {trace : Transitions first last} ->
  RetireSpine nameEq keyEq root owner n trace ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace
retireSpineTrail (RetireEmpty state) = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state
retireSpineTrail (RetireSnoc {cut} {last} earlier latest) = appendAvailability (retireSpineTrail earlier)
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (foreignRetireEdge latest) NoTransitions
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd last))

||| Replayed suffix capital, not a suffix oracle: the consumer gets the
||| produced exact native spine, its action word and the pointwise endpoint.
public export
record ReplayedRetireSpine (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root, owner : name) (n : Nat)
  {oldFirst, oldEnd, current : SystemState name key value world error} {oldTrace : Transitions oldFirst oldEnd}
  (0 original : RetireSpine nameEq keyEq root owner n oldTrace) where
  constructor MkReplayedRetireSpine
  replayedRetireEnd : SystemState name key value world error
  replayedRetireTrace : Transitions current replayedRetireEnd
  replayedRetireRun : RetireSpine nameEq keyEq root owner n replayedRetireTrace
  0 replayedRetireWord : nativeActionWord (retireSpineTrail original) = nativeActionWord (retireSpineTrail replayedRetireRun)
  0 replayedRetireEndpoint : RegistryExtensional name key world error value nameEq oldEnd replayedRetireEnd
  0 replayedRetireValid : registryWellFormed @{nameEq} @{keyEq} replayedRetireEnd = True

||| Structural suffix replay using only the actual retire spine and
||| extensionality at its entry. Each native target, child lookup and tag
||| are rebuilt. Ordered action labels and the final world/lookups follow.
export
0 replayRetireSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {root, owner : name} -> {n : Nat} ->
  {oldFirst, oldEnd : SystemState name key value world error} -> {oldTrace : Transitions oldFirst oldEnd} ->
  (current : SystemState name key value world error) ->
  (original : RetireSpine nameEq keyEq root owner n oldTrace) ->
  (0 same : RegistryExtensional name key world error value nameEq oldFirst current) ->
  (0 valid : registryWellFormed @{nameEq} @{keyEq} current = True) ->
  ReplayedRetireSpine name key world error value nameEq keyEq root owner n {current} original
replayRetireSpine nameEq keyEq current (RetireEmpty old) same valid =
  MkReplayedRetireSpine current NoTransitions (RetireEmpty current) Refl same valid
replayRetireSpine nameEq keyEq current (RetireSnoc {n = m} {cut} {last} earlier latest) same valid =
  case replayRetireSpine nameEq keyEq current earlier same valid of
    MkReplayedRetireSpine newCut copyTrace copied word sameCut goodCut =>
      case checkedRetireAcrossExtensional nameEq keyEq (retiredChild latest) cut last newCut ORetireTag
        (retireChecked latest) sameCut goodCut of
        MkCheckedExtensionalStep newEnd checked newEndpoint =>
          finish newCut newEnd copyTrace copied word
            (MkForeignRetire (retiredChild latest) (retiredPayload latest)
              (trans (sym (extensionalLookup sameCut (retiredChild latest))) (retireFound latest))
              (retireParent latest) (retireForeign latest) (retireDifferent latest) goodCut checked)
            Refl newEndpoint
  where
    0 finish :
      (newCut, newEnd : SystemState name key value world error) ->
      (copyTrace : Transitions current newCut) -> (copy : RetireSpine nameEq keyEq root owner m copyTrace) ->
      (0 word : nativeActionWord (retireSpineTrail earlier) = nativeActionWord (retireSpineTrail copy)) ->
      (late : ForeignRetire name key world error value nameEq keyEq root owner newCut newEnd) ->
      (0 label : retiredChild latest = retiredChild late) ->
      (0 endpoint : RegistryExtensional name key world error value nameEq last newEnd) ->
      ReplayedRetireSpine name key world error value nameEq keyEq root owner (S m) {current} (RetireSnoc earlier latest)
    finish newCut newEnd copyTrace copy word late label endpoint = MkReplayedRetireSpine newEnd
      (appendTransitions copyTrace (MoreTransitions (foreignRetireEdge late) NoTransitions))
      (RetireSnoc copy late)
      (trans (nativeWordAppend (retireSpineTrail earlier)
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (foreignRetireEdge latest) NoTransitions
          (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd last)))
        (trans (cong (\actions => actions ++ [ORetire (retiredChild latest)]) word)
          (trans (cong (\child => nativeActionWord (retireSpineTrail copy) ++ [ORetire child]) label)
            (sym (nativeWordAppend (retireSpineTrail copy)
              (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep newCut (foreignRetireEdge late) NoTransitions
                (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd newEnd)))))))
      endpoint (checkedActionTargetValid nameEq keyEq (ORetire (retiredChild late)) newCut newEnd ORetireTag (retireChecked late))

||| Preserve the proof of source-aware owner classification across physical
||| concatenation. Neither list labels nor matching raw names prove this.
export
0 ownedTrailsAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} ->
  {pre : Transitions first cut} -> {post : Transitions cut last} ->
  (nameEq : DecEq name) -> (owner : name) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value post) ->
  (0 beforeOwned : All (\event => fst event = Just owner) (phaseEvents nameEq left)) ->
  (0 afterOwned : All (\event => fst event = Just owner) (phaseEvents nameEq right)) ->
  All (\event => fst event = Just owner) (phaseEvents nameEq (appendAvailability left right))
ownedTrailsAppend nameEq owner (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) right beforeOwned afterOwned = afterOwned
ownedTrailsAppend nameEq owner
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later)
  right (headOwned :: tailOwned) afterOwned = headOwned :: ownedTrailsAppend nameEq owner later right tailOwned afterOwned

||| Every edge of the admitted run is classified internal at its own
||| source. The role follows from the actual installed child lookup.
export
0 retireSpineOwned : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {first, last : SystemState name key value world error} -> {n : Nat} -> {trace : Transitions first last} ->
  (run : RetireSpine nameEq keyEq root owner n trace) ->
  All (\event => fst event = Just owner) (phaseEvents nameEq (retireSpineTrail run))
retireSpineOwned (RetireEmpty state) = []
retireSpineOwned {nameEq} {owner} (RetireSnoc {cut} {last} earlier latest) =
  ownedTrailsAppend nameEq owner (retireSpineTrail earlier)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (foreignRetireEdge latest) NoTransitions
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd last))
    (retireSpineOwned earlier) (owned :: [])
  where
    0 owned : phaseActionOwner nameEq cut (ORetire (retiredChild latest)) = Just owner
    owned = rewrite retireFound latest in cong phaseParentOwner (retireParent latest)

||| Relate any two fully internal native suffixes, retaining their real
||| sources on either side. The two words need not be identified pointwise.
export
0 ownedSuffixesExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (nameEq : DecEq name) -> (owner : name) ->
  (leftTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value left) ->
  (rightTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value right) ->
  (0 leftOwned : All (\event => fst event = Just owner) (phaseEvents nameEq leftTrail)) ->
  (0 rightOwned : All (\event => fst event = Just owner) (phaseEvents nameEq rightTrail)) ->
  SameExternalOrchestration nameEq left right
ownedSuffixesExternal nameEq owner (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd leftState)
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd rightState) leftOwned rightOwned = SameExternalOrchestrationEnd
ownedSuffixesExternal nameEq owner left@(DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd leftState)
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later)
  leftOwned (headOwned :: tailOwned) =
  SkipRightInternal (Fired ne ke action tag checked) rest
    (\root => absurd (trans (sym (rootInputHasNoPhaseOwner nameEq (Fired ne ke action tag checked) root)) headOwned))
    (ownedSuffixesExternal nameEq owner left later leftOwned tailOwned)
ownedSuffixesExternal nameEq owner
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later)
  right (headOwned :: tailOwned) rightOwned =
  SkipLeftInternal (Fired ne ke action tag checked) rest
    (\root => absurd (trans (sym (rootInputHasNoPhaseOwner nameEq (Fired ne ke action tag checked) root)) headOwned))
    (ownedSuffixesExternal nameEq owner later right tailOwned rightOwned)

||| Prepend one produced native late edge to its replayed native suffix.
||| Snoc representation changes, but the result index is exactly `More`.
export
0 prependRetireSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {first, middle, last : SystemState name key value world error} -> {n : Nat} -> {rest : Transitions middle last} ->
  (step : ForeignRetire name key world error value nameEq keyEq root owner first middle) ->
  (suffix : RetireSpine nameEq keyEq root owner n rest) ->
  RetireSpine nameEq keyEq root owner (S n) (MoreTransitions (foreignRetireEdge step) rest)
prependRetireSpine {first} step (RetireEmpty state) = RetireSnoc (RetireEmpty first) step
prependRetireSpine step (RetireSnoc earlier latest) = RetireSnoc (prependRetireSpine step earlier) latest
