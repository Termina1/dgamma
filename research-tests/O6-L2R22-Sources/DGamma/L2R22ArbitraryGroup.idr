module DGamma.L2R22ArbitraryGroup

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
import DGamma.L2R3Attached
import DGamma.L2R3ForcedClosure
import DGamma.L2R5CurrentCut
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R17PhaseInterval
import DGamma.L2R19PrefixPhases
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R21Group
import DGamma.L2R22GroupMeasure
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any finite number of later roots. Each owns its actual checked birth,
||| an independently sized native Retire delay, and absence of an own release
||| in the shared historical prefix. No target catalog, placement, or phase
||| is supplied. The zero-length suffix is genuinely NoTransitions.
public export
data OrderedGroupTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {initial, boundary : SystemState name key value world error} -> {pre : Transitions initial boundary} ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  OrderedTailDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {initial, boundary : SystemState name key value world error} -> {pre : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
    (state : SystemState name key value world error) -> OrderedGroupTail nameEq keyEq owner base (NoTransitions {state})
  OrderedTailBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} -> {n : Nat} ->
    {initial, boundary : SystemState name key value world error} -> {pre : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
    {first, cut, born, last : SystemState name key value world error} ->
    {prefixRun : Transitions first cut} -> {rest : Transitions born last} ->
    (root : name) -> (component : Component key value world error) ->
    (delay : RetireSpine nameEq keyEq root owner n prefixRun) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) cut = Just (OInsertTag, born)) ->
    (0 noOwnRelease : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq component 0 bound base = []) ->
    (more : OrderedGroupTail nameEq keyEq owner base rest) ->
    OrderedGroupTail nameEq keyEq owner base
      (appendTransitions prefixRun (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) rest))

||| Reify the checked tail from its structural spine; all dependent source
||| states come from the authentic root/retire plans.
public export
0 orderedTailTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {trace : Transitions first last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  OrderedGroupTail nameEq keyEq owner base trace -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace
orderedTailTrail (OrderedTailDone state) = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state
orderedTailTrail {nameEq} {keyEq} (OrderedTailBirth {cut} {rest} root comp delay checked noOwnRelease more) =
  appendAvailability (retireSpineTrail delay)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (Fired nameEq keyEq (OInsert root Root comp) OInsertTag checked)
      rest (orderedTailTrail more))

||| Scanning one native gap consumes exactly that many physical ordinals.
||| No release appears in the gap or its following root birth.
export
0 delayedBirthScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {n : Nat} ->
  {initial, boundary, first, cut, born, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {delayTrace : Transitions first cut} -> {rest : Transitions born last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  (component, observing : Component key value world error) -> (offset, bound : Nat) ->
  (delay : RetireSpine nameEq keyEq root owner n delayTrace) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) cut = Just (OInsertTag, born)) ->
  (more : OrderedGroupTail nameEq keyEq owner base rest) ->
  (scanRootCatalog offset (appendAvailability (retireSpineTrail delay) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest (orderedTailTrail more))) =
    MkRootCatalogEntry (n + offset) root component :: scanRootCatalog (S (n + offset)) (orderedTailTrail more),
   scanReleaseOrdinals nameEq keyEq observing offset bound (appendAvailability (retireSpineTrail delay) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest (orderedTailTrail more))) =
    scanReleaseOrdinals nameEq keyEq observing (S (n + offset)) bound (orderedTailTrail more))
delayedBirthScans {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {n} {cut} {born} {delayTrace} {rest}
  component observing offset bound delay checked more =
  case retireNativeScanAppend nameEq keyEq observing offset bound (retireSpineTrail delay) next of
    (catalog, releases) =>
      (trans catalog (rewrite fst (snd gapFacts) in rewrite fst gapFacts in Refl),
       trans releases (rewrite snd (snd gapFacts) in rewrite andFalseFalse ((transitionCount delayTrace + offset) < bound) in
         cong (\ordinal => scanReleaseOrdinals nameEq keyEq observing (S (ordinal + offset)) bound (orderedTailTrail more)) (fst gapFacts)))
  where
    0 next : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest)
    next = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest (orderedTailTrail more)
    0 gapFacts : (transitionCount delayTrace = n, scanRootCatalog offset (retireSpineTrail delay) = [],
      scanReleaseOrdinals nameEq keyEq observing offset bound (retireSpineTrail delay) = [])
    gapFacts = retireSpineScans nameEq keyEq observing offset bound delay

||| Same native gap calculation for an independently produced indexed
||| trail. Consumers attach scan evidence at construction, without assuming
||| equality of two reifications of the same chain.
export
0 nativeGapBirthFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {n : Nat} ->
  {first, cut, born, last : SystemState name key value world error} ->
  {delayTrace : Transitions first cut} -> {rest : Transitions born last} ->
  (component, observing : Component key value world error) -> (offset, bound : Nat) ->
  (delay : RetireSpine nameEq keyEq root owner n delayTrace) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) cut = Just (OInsertTag, born)) ->
  (tailWitness : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest) ->
  (scanRootCatalog offset (appendAvailability (retireSpineTrail delay) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest tailWitness)) =
    MkRootCatalogEntry (n + offset) root component :: scanRootCatalog (S (n + offset)) tailWitness,
   scanReleaseOrdinals nameEq keyEq observing offset bound (appendAvailability (retireSpineTrail delay) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest tailWitness)) =
    scanReleaseOrdinals nameEq keyEq observing (S (n + offset)) bound tailWitness)
nativeGapBirthFacts {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {n} {cut} {born} {delayTrace} {rest}
  component observing offset bound delay checked tailWitness =
  case retireNativeScanAppend nameEq keyEq observing offset bound (retireSpineTrail delay) next of
    (catalog, releases) =>
      (trans catalog (rewrite fst (snd gapFacts) in rewrite fst gapFacts in Refl),
       trans releases (rewrite snd (snd gapFacts) in rewrite andFalseFalse ((transitionCount delayTrace + offset) < bound) in
         cong (\ordinal => scanReleaseOrdinals nameEq keyEq observing (S (ordinal + offset)) bound tailWitness) (fst gapFacts)))
  where
    0 next : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest)
    next = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest tailWitness
    0 gapFacts : (transitionCount delayTrace = n, scanRootCatalog offset (retireSpineTrail delay) = [],
      scanReleaseOrdinals nameEq keyEq observing offset bound (retireSpineTrail delay) = [])
    gapFacts = retireSpineScans nameEq keyEq observing offset bound delay

||| Producer-owned literal native reification and complete source history.
||| No equality between differently reified availability proofs is required.
public export
record ObservedGroupTail (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, boundary, first, last : SystemState name key value world error}
  {pre : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre)
  (trace : Transitions first last) where
  constructor MkObservedGroupTail
  observedGroupTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace
  0 noNewGroupRelease : (observing : Component key value world error) -> (offset, bound : Nat) ->
    scanReleaseOrdinals nameEq keyEq observing offset bound observedGroupTrail = []
  0 actualLaterMembers : (offset : Nat) -> (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog offset observedGroupTrail)) ->
    (LTE offset (catalogOrdinal entry), (bound : Nat) -> scanReleaseOrdinals nameEq keyEq (catalogComponent entry) 0 bound base = [])

||| Prepend one checked delayed birth to the producer's actual reified tail.
||| The selected release history and physical bound follow from membership
||| in the newly scanned catalog, never from a caller-selected target list.
export
0 observeDelayedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {n : Nat} ->
  {initial, boundary, first, cut, born, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {delayTrace : Transitions first cut} -> {rest : Transitions born last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  (component : Component key value world error) ->
  (delay : RetireSpine nameEq keyEq root owner n delayTrace) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) cut = Just (OInsertTag, born)) ->
  (0 noOwnRelease : (b : Nat) -> scanReleaseOrdinals nameEq keyEq component 0 b base = []) ->
  ObservedGroupTail name key world error value nameEq keyEq base rest ->
  ObservedGroupTail name key world error value nameEq keyEq base
    (appendTransitions delayTrace (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) rest))
observeDelayedBirth {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {n} {cut} {born} {base} {delayTrace} {rest}
  component delay checked noOwnRelease (MkObservedGroupTail laterTrail laterSilent laterMembers) =
  MkObservedGroupTail actual silent newMembers
  where
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions delayTrace (MoreTransitions (Fired {before = cut} {afterState = born} nameEq keyEq (OInsert root Root component) OInsertTag checked) rest))
    actual = appendAvailability (retireSpineTrail delay) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut
      (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) rest laterTrail)
    0 silent : (observing : Component key value world error) -> (offset, bound : Nat) ->
      scanReleaseOrdinals nameEq keyEq observing offset bound actual = []
    silent observing offset bound = trans (snd (nativeGapBirthFacts component observing offset bound delay checked laterTrail))
      (laterSilent observing (S (n + offset)) bound)
    0 newMembers : (offset : Nat) -> (entry : RootCatalogEntry name key world error value) ->
      (0 member : Elem entry (scanRootCatalog offset actual)) ->
      (LTE offset (catalogOrdinal entry), (bound : Nat) -> scanReleaseOrdinals nameEq keyEq (catalogComponent entry) 0 bound base = [])
    newMembers offset entry member = select entry (replace {p = Elem entry}
      (fst (nativeGapBirthFacts component component offset 0 delay checked laterTrail)) member)
      where
        0 boundHere : LTE offset (n + offset)
        boundHere = replace {p = LTE offset} (plusCommutative offset n) (lteAddRight offset)
        0 select : (item : RootCatalogEntry name key world error value) ->
          (0 found : Elem item (MkRootCatalogEntry (n + offset) root component :: scanRootCatalog (S (n + offset)) laterTrail)) ->
          (LTE offset (catalogOrdinal item), (bound : Nat) -> scanReleaseOrdinals nameEq keyEq (catalogComponent item) 0 bound base = [])
        select _ Here = (boundHere, noOwnRelease)
        select item (There found) = case laterMembers (S (n + offset)) item found of
          (laterBound, absent) => (transitive (lteSuccRight boundHere) laterBound, absent)

||| Arbitrary-length executable spine fold at quantity zero. Tail scans
||| are provided by this fold, not by an external list or membership oracle.
export
0 observeGroupTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {trace : Transitions first last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  OrderedGroupTail nameEq keyEq owner base trace -> ObservedGroupTail name key world error value nameEq keyEq base trace
observeGroupTail (OrderedTailDone state) = MkObservedGroupTail (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state)
  (\_, _, _ => Refl) (\_, _, member => absurd member)
observeGroupTail (OrderedTailBirth root comp delay checked noOwnRelease more) =
  observeDelayedBirth comp delay checked noOwnRelease (observeGroupTail more)

||| The physical prefix and seed stay literal. The structural tail, not a
||| list of target roots, determines the remaining checked schedule.
public export
0 orderedWholeTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed : name} ->
  {firstComp : Component key value world error} ->
  {initial, boundary, afterFirst, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions afterFirst last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  ObservedGroupTail name key world error value nameEq keyEq base post ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck) post))
orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} {boundary} {post} base firstCheck run =
  appendAvailability base (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary
    (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck) post (observedGroupTrail run))

||| Native whole catalog: one seed followed by the actual dynamically sized
||| tail. Releases of every observed component are prefix-local.
export
0 orderedWholeScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, owner : name} ->
  {firstComp : Component key value world error} ->
  {initial, boundary, afterFirst, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions afterFirst last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (run : ObservedGroupTail name key world error value nameEq keyEq base post) ->
  (observing : Component key value world error) -> (bound : Nat) ->
  (scanRootCatalog 0 (orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} base firstCheck run) =
    MkRootCatalogEntry (transitionCount pre + 0) seed firstComp :: scanRootCatalog (S (transitionCount pre + 0)) (observedGroupTrail run),
   scanReleaseOrdinals nameEq keyEq observing 0 bound (orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} base firstCheck run) =
    scanReleaseOrdinals nameEq keyEq observing 0 bound base)
orderedWholeScans {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {firstComp} {boundary} {afterFirst} {pre} {post}
  base ready firstCheck run observing bound =
  case retireNativeScanAppend nameEq keyEq observing 0 bound base continuation of
    (catalog, release) =>
      (trans catalog (rewrite releasePrefixCatalog ready in Refl),
       trans release (rewrite andFalseFalse ((transitionCount pre + 0) < bound) in
         trans (cong (scanReleaseOrdinals nameEq keyEq observing 0 bound base ++)
           (noNewGroupRelease run observing (S (transitionCount pre + 0)) bound))
           (appendNilRightNeutral (scanReleaseOrdinals nameEq keyEq observing 0 bound base))))
  where
    0 continuation : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = boundary} {afterState = afterFirst} nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck) post)
    continuation = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary
      (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck) post (observedGroupTrail run)

||| Filtering later entries with empty releases does not change the actual
||| concatMap accumulator (which already contains the seed release).
export
0 noReleasesInFilteredTail : {item : Type} ->
  (guard : item -> Bool) -> (releases : item -> List Nat) -> (items : List item) -> (start : List Nat) ->
  (0 each : (candidate : item) -> (0 found : Elem candidate items) -> releases candidate = []) ->
  foldl (\acc, entry => acc ++ releases entry) start (filter guard items) = start
noReleasesInFilteredTail guard releases [] start each = Refl
noReleasesInFilteredTail guard releases (head :: tail) start each = next (guard head) Refl
  where
    0 fromTail : foldl (\acc, entry => acc ++ releases entry) start (filter guard tail) = start
    fromTail = noReleasesInFilteredTail guard releases tail start (\candidate, found => each candidate (There found))
    0 next : (observed : Bool) -> (0 exact : guard head = observed) ->
      foldl (\acc, entry => acc ++ releases entry) start (filter guard (head :: tail)) = start
    next False exact = trans (cong (foldl (\acc, entry => acc ++ releases entry) start) (filterObservedHead guard head tail False exact)) fromTail
    next True exact = trans (cong (foldl (\acc, entry => acc ++ releases entry) start) (filterObservedHead guard head tail True exact))
      (trans (cong (\first => foldl (\acc, entry => acc ++ releases entry) first (filter guard tail))
        (trans (cong (start ++) (each head Here)) (appendNilRightNeutral start))) fromTail)

||| The inherited common maximum from one real key release and any number
||| of earlier/later catalog entries without their own release. This is
||| arithmetic over producer-owned observations, not a phase oracle.
export
0 inheritedAnchorAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (first : RootCatalogEntry name key world error value) -> (later : List (RootCatalogEntry name key world error value)) ->
  (slot, bound : Nat) ->
  (0 actual : scanRootCatalog 0 whole = first :: later) -> (0 before : LTE (catalogOrdinal first) bound) ->
  (0 released : scanReleaseOrdinals nameEq keyEq (catalogComponent first) 0 (catalogOrdinal first) whole = [slot]) ->
  (0 noOther : (entry : RootCatalogEntry name key world error value) -> (0 seen : Elem entry later) ->
      scanReleaseOrdinals nameEq keyEq (catalogComponent entry) 0 (catalogOrdinal entry) whole = []) ->
  anchorOf nameEq keyEq whole bound = Just (S slot)
inheritedAnchorAt {name} {key} {world} {error} {value} nameEq keyEq whole first later slot bound actual before released noOther =
  trans (cong (\catalog => lastReleaseCut (concatMap releases (filter keep catalog))) actual)
    (trans (cong (\items => lastReleaseCut (concatMap releases items))
      (filterObservedHead keep first later True (nativeLe (catalogOrdinal first) bound before)))
      (cong lastReleaseCut (trans
        (cong (\acc => foldl (\current, entry => current ++ releases entry) acc (filter keep later)) released)
        (noReleasesInFilteredTail keep releases later [slot] noOther))))
  where
    0 releases : RootCatalogEntry name key world error value -> List Nat
    releases entry = scanReleaseOrdinals nameEq keyEq (catalogComponent entry) 0 (catalogOrdinal entry) whole
    0 keep : RootCatalogEntry name key world error value -> Bool
    keep entry = catalogOrdinal entry <= bound
    0 nativeLe : (x,y : Nat) -> (0 ordered : LTE x y) -> (x <= y) = True
    nativeLe Z Z _ = Refl
    nativeLe Z (S y) _ = Refl
    nativeLe (S x) (S y) (LTESucc earlier) = nativeLe x y earlier
    nativeLe (S x) Z ordered = absurd ordered

||| The first actual catalog member is key-forced by its owned release.
||| No condition on the number of ordered later births is needed.
export
0 firstCatalogMemberKeyForced : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (first : RootCatalogEntry name key world error value) -> (later : List (RootCatalogEntry name key world error value)) -> (slot : Nat) ->
  (0 actual : scanRootCatalog 0 whole = first :: later) ->
  (0 released : scanReleaseOrdinals nameEq keyEq (catalogComponent first) 0 (catalogOrdinal first) whole = [slot]) ->
  keyForcedOrdinal nameEq keyEq whole (catalogOrdinal first) = True
firstCatalogMemberKeyForced nameEq keyEq whole first later slot actual released =
  trans (cong (any (\entry => catalogOrdinal entry == catalogOrdinal first &&
    not (null (scanReleaseOrdinals nameEq keyEq (catalogComponent entry) 0 (catalogOrdinal entry) whole)))) actual)
    (rewrite selfEq (catalogOrdinal first) in rewrite released in alreadyTrue
      (\entry => catalogOrdinal entry == catalogOrdinal first &&
        not (null (scanReleaseOrdinals nameEq keyEq (catalogComponent entry) 0 (catalogOrdinal entry) whole))) later)
  where
    0 selfEq : (n : Nat) -> (n == n) = True
    selfEq Z = Refl
    selfEq (S n) = selfEq n
    0 alreadyTrue : {a : Type} -> (test : a -> Bool) -> (xs : List a) ->
      foldl (\acc, item => acc || test item) True xs = True
    alreadyTrue test [] = Refl
    alreadyTrue test (_ :: rest) = alreadyTrue test rest

||| All native members of the arbitrarily delayed same-release group have an
||| actual phase. Their common historical interval is rebuilt once from the
||| owned release prefix, without a list of target phases or target members.
export
0 arbitraryGroupPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, seed : name} ->
  {firstComp : Component key value world error} ->
  {initial, boundary, afterFirst, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions afterFirst last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (observed : ObservedGroupTail name key world error value nameEq keyEq base post) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} base firstCheck observed))) ->
  (ForcedOnTrace nameEq keyEq (orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} base firstCheck observed) (catalogOrdinal entry),
   ForcedRootPhase name key world error value nameEq keyEq (orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} base firstCheck observed) entry)
arbitraryGroupPhases {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {firstComp}
  {boundary} {last} {pre} {post} base ready firstCheck observed entry member =
  case intervalFromPrefixTests nameEq keyEq base firstComp (soleReleaseSlot ready) (physicalReleaseBit ready) (releaseHistoryBit ready) of
    (actor ** interval) => byRank actor interval entry (replace {p = Elem entry} catalog member)
  where
    0 firstPosition : Nat
    firstPosition = transitionCount pre + 0
    0 firstEntry : RootCatalogEntry name key world error value
    firstEntry = MkRootCatalogEntry firstPosition seed firstComp
    0 laterEntries : List (RootCatalogEntry name key world error value)
    laterEntries = scanRootCatalog (S firstPosition) (observedGroupTrail observed)
    0 continuation : Transitions boundary last
    continuation = MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck) post
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre continuation)
    whole = orderedWholeTrail {nameEq} {keyEq} {seed} {firstComp} base firstCheck observed
    0 sourceBeforeSeed : LTE (transitionCount pre) firstPosition
    sourceBeforeSeed = lteAddRight (transitionCount pre)
    0 catalog : scanRootCatalog 0 whole = firstEntry :: laterEntries
    catalog = fst (orderedWholeScans base ready firstCheck observed firstComp firstPosition)
    0 seedMember : Elem firstEntry (scanRootCatalog 0 whole)
    seedMember = replace {p = Elem firstEntry} (sym catalog) Here
    0 released : scanReleaseOrdinals nameEq keyEq firstComp 0 firstPosition whole = [soleReleaseSlot ready]
    released = trans (snd (orderedWholeScans base ready firstCheck observed firstComp firstPosition))
      (soleCompletedRelease ready firstPosition sourceBeforeSeed)
    0 noOther : (item : RootCatalogEntry name key world error value) -> (0 found : Elem item laterEntries) ->
      scanReleaseOrdinals nameEq keyEq (catalogComponent item) 0 (catalogOrdinal item) whole = []
    noOther item found = trans (snd (orderedWholeScans base ready firstCheck observed (catalogComponent item) (catalogOrdinal item)))
      (snd (actualLaterMembers observed (S firstPosition) item found) (catalogOrdinal item))
    0 seedForced : keyForcedOrdinal nameEq keyEq whole firstPosition = True
    seedForced = firstCatalogMemberKeyForced nameEq keyEq whole firstEntry laterEntries (soleReleaseSlot ready) catalog released
    0 keySeed : ForcedOnTrace nameEq keyEq whole firstPosition
    keySeed = KeyForces (elemMap catalogOrdinal seedMember) seedForced
    0 makePhase : (actor : name) -> NativePhaseInterval name key world error value nameEq actor firstComp pre (soleReleaseSlot ready) ->
      (item : RootCatalogEntry name key world error value) -> (0 afterSeed : LTE firstPosition (catalogOrdinal item)) ->
      ForcedRootPhase name key world error value nameEq keyEq whole item
    makePhase actor interval item afterSeed = phaseFromPreservedPrefixInterval nameEq keyEq whole continuation Refl item firstEntry
      (soleReleaseSlot ready) actor seedMember afterSeed seedForced
      (inheritedAnchorAt nameEq keyEq whole firstEntry laterEntries (soleReleaseSlot ready) (catalogOrdinal item) catalog afterSeed released noOther)
      (transitive (replace {p = \bound => LTE bound firstPosition} (releaseCompletesPrefix ready) sourceBeforeSeed) afterSeed) interval
    0 byRank : (actor : name) -> NativePhaseInterval name key world error value nameEq actor firstComp pre (soleReleaseSlot ready) ->
      (item : RootCatalogEntry name key world error value) -> (0 found : Elem item (firstEntry :: laterEntries)) ->
      (ForcedOnTrace nameEq keyEq whole (catalogOrdinal item), ForcedRootPhase name key world error value nameEq keyEq whole item)
    byRank actor interval _ Here = (keySeed, makePhase actor interval firstEntry reflexive)
    byRank actor interval item (There found) = laterPhase (fst (actualLaterMembers observed (S firstPosition) item found))
      where
        0 laterPhase : (0 ordered : LT firstPosition (catalogOrdinal item)) ->
          (ForcedOnTrace nameEq keyEq whole (catalogOrdinal item), ForcedRootPhase name key world error value nameEq keyEq whole item)
        laterPhase ordered = (OrderForces keySeed (elemMap catalogOrdinal (replace {p = Elem item} (sym catalog) (There found))) ordered,
          makePhase actor interval item (lteSuccLeft ordered))

||| The leftover native retire-only run may follow a compacted bundle. It
||| contributes neither root births nor a new key release at any offset.
export
0 observeRetirementAfterGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {trace : Transitions first last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  (run : RetireSpine nameEq keyEq root owner n trace) -> ObservedGroupTail name key world error value nameEq keyEq base trace
observeRetirementAfterGroup {nameEq} {keyEq} run = MkObservedGroupTail (retireSpineTrail run)
  (\observing, offset, bound => snd (snd (retireSpineScans nameEq keyEq observing offset bound run)))
  (\offset, entry, member => absurd (replace {p = Elem entry}
    (fst (snd (retireSpineScans nameEq keyEq (catalogComponent entry) offset 0 run))) member))
