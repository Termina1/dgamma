module DGamma.CP5R216RightReleaseRanges

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableMappedOrderSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5R216NativeRelease
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 distinctMembersOrder : {a : Type} -> {x, y : a} -> {items : List a} ->
  Not (x = y) -> Elem x items -> Elem y items -> Either (BeforeIn x y items) (BeforeIn y x items)
distinctMembersOrder different Here Here = void (different Refl)
distinctMembersOrder different Here (There yAfter) = Left (BeforeHere yAfter)
distinctMembersOrder different (There xAfter) Here = Right (BeforeHere xAfter)
distinctMembersOrder different (There xAfter) (There yAfter) = case distinctMembersOrder different xAfter yAfter of
  Left before => Left (BeforeThere before)
  Right reverse => Right (BeforeThere reverse)

||| Recover owner member order from two real, ordered physical ranges. This
||| does not require the RIGHT block(s) to have a first root or equal tail.
export
0 orderedReleasesDetermineOwnerOrder :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b : name} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) -> {roster : List name} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq roster trace) ->
  (aIn : Elem a roster) -> (bIn : Elem b roster) -> Not (a = b) ->
  (i, j : Nat) ->
  (LTE (transitionCount (traceBeforeBlock (decomposedBlock blocks a aIn))) i,
   LT i (transitionCount (prefixThroughBlock (decomposedBlock blocks a aIn)))) ->
  (LTE (transitionCount (traceBeforeBlock (decomposedBlock blocks b bIn))) j,
   LT j (transitionCount (prefixThroughBlock (decomposedBlock blocks b bIn)))) ->
  LT i j -> BeforeIn a b roster
orderedReleasesDetermineOwnerOrder {a} {b} trace blocks aIn bIn different i j (alo, ahi) (blo, bhi) ordered =
  case distinctMembersOrder different aIn bIn of
    Left before => before
    Right reversed => void (LTImpliesNotGTE ordered (lteSuccLeft (releaseRangesFollowBlocks trace
      (decomposedBlock blocks b bIn) (decomposedBlock blocks a aIn)
      (decomposedBlocksFollowOrder blocks b a bIn aIn reversed) j i bhi alo)))

||| Inversion at the exact dependent transition of a real core. Membership
||| is used only for the checked source lookup; ordinal order is handled by
||| the separate framing and disjoint-range proofs.
export
0 coreOwnedRemoveSource :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {owner : name} ->
  {lo, hi, before, after : SystemState name key value world error} -> {core : Transitions lo hi} ->
  ActorLifecycleCore nameEq owner core -> (step : Transition before after) -> OccursIn step core ->
  (child : name) -> transitionAction step = ORemove child ->
  (fiber : Fiber name key value world error **
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry before) = Just fiber,
     fiberParent fiber = ChildOf owner))
coreOwnedRemoveSource CoreLifecycleEnd step inCore child action impossible
coreOwnedRemoveSource (CoreLifecycleStep _ _ life own _ ) step OccursHere child action =
  void (case trans (sym (cong isLifecycleAction action)) life of Refl impossible)
coreOwnedRemoveSource (CoreYieldedRegistrationStep _ _ inserted _) step OccursHere child action =
  void (case trans (sym inserted) action of Refl impossible)
coreOwnedRemoveSource (CoreChildRetireStep _ _ _ _ found parent retained _) step OccursHere child action =
  void (case trans (sym retained) action of Refl impossible)
coreOwnedRemoveSource (CoreChildRemoveStep _ _ _ fiber found parent removed _) step OccursHere child action =
  case trans (sym removed) action of Refl => (fiber ** (found, parent))
coreOwnedRemoveSource (CoreLifecycleStep _ _ _ _ tail) step (OccursLater later) child action = coreOwnedRemoveSource tail step later child action
coreOwnedRemoveSource (CoreYieldedRegistrationStep _ _ _ tail) step (OccursLater later) child action = coreOwnedRemoveSource tail step later child action
coreOwnedRemoveSource (CoreChildRetireStep _ _ _ _ _ _ _ tail) step (OccursLater later) child action = coreOwnedRemoveSource tail step later child action
coreOwnedRemoveSource (CoreChildRemoveStep _ _ _ _ _ _ _ tail) step (OccursLater later) child action = coreOwnedRemoveSource tail step later child action

||| The right block can be root-free. Its core release is independently
||| located and checked, with metadata from its real prefix source registry.
public export
record OwnedCoreRelease
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name) (keyEq : DecEq key)
  (owner, child : name)
  {first, last : SystemState name key value world error} {trace : Transitions first last}
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) where
  constructor MkOwnedCoreRelease
  0 ownedReleaseOccurrence : LocatedActionOccurrence (ORemove child) trace
  0 ownedReleaseSource : Fiber name key value world error
  0 ownedReleaseLookup : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child
    (registry (actionBeforeState ownedReleaseOccurrence)) = Just ownedReleaseSource
  0 ownedReleaseParent : fiberParent ownedReleaseSource = ChildOf owner
  0 ownedReleaseBegin : LTE (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal ownedReleaseOccurrence)
  0 ownedReleaseEnd : LT (locatedActionOrdinal ownedReleaseOccurrence) (transitionCount (prefixThroughBlock block))

||| Rebuild a truly owned right range from the captured core split, raw
||| location and native core constructors, with no supplied owner lookup.
export
0 locateOwnedCoreRemove :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, child : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) ->
  {cut : SystemState name key value world error} -> (core : Transitions (blockStart block) cut) ->
  (tail : Transitions cut (blockEnd block)) -> (coreSplit : appendTransitions core tail = blockBody block) ->
  ActorLifecycleCore nameEq owner core -> (hit : LocatedActionOccurrence (ORemove child) core) ->
  (result : OwnedCoreRelease name key world error value nameEq keyEq owner child block **
    locatedActionOrdinal (ownedReleaseOccurrence result) = transitionCount (prefixToBlockOpening block) + locatedActionOrdinal hit)
locateOwnedCoreRemove {name} {key} {world} {error} {value} {nameEq} {child} block core tail split only hit =
  case coreOwnedRemoveSource only (locatedTransition hit) (o19LocatedMember hit) child (locatedAction hit) of
    (fiber ** (found, parent)) => case frameReleaseHit NoTransitions core tail split hit of
      (bodyHit ** (bodySource, bodyAt)) => case releaseHitThroughBlock block bodyHit of
        (global ** (globalSource, globalAt)) =>
          (MkOwnedCoreRelease global fiber
            (replace {p = \state => lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry state) = Just fiber}
              (sym (trans globalSource bodySource)) found) parent
            (replace {p = LTE (transitionCount (traceBeforeBlock block))} (sym globalAt)
              (Control.Relation.transitive (replace {p = LTE (transitionCount (traceBeforeBlock block))}
                (sym (o19TransitionCountAppend (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)))
                (lteAddRight (transitionCount (traceBeforeBlock block)))) (lteAddRight (transitionCount (prefixToBlockOpening block)))))
            (replace {p = \n => LT n (transitionCount (prefixThroughBlock block))} (sym globalAt)
              (replace {p = LT (transitionCount (prefixToBlockOpening block) + locatedActionOrdinal bodyHit)}
                (sym (o19TransitionCountAppend (prefixToBlockOpening block) (blockBody block)))
                (replace {p = \n => LTE n (transitionCount (prefixToBlockOpening block) + transitionCount (blockBody block))}
                  (sym (plusSuccRightSucc (transitionCount (prefixToBlockOpening block)) (locatedActionOrdinal bodyHit)))
                  (plusLteMonotoneLeft (transitionCount (prefixToBlockOpening block)) _ _ (releaseHitInBounds bodyHit))))) **
            trans globalAt (cong (transitionCount (prefixToBlockOpening block) +) bodyAt))

||| Reclassify the reached native block itself. Do not copy source marks.
export
0 classifyReachedNativeBlock :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) ->
  Either (NoRootOrchestration nameEq (blockBody block))
    (action : Action name key value world error ** StableFirstRoot name key world error value nameEq (blockBody block) action)
classifyReachedNativeBlock block =
  case nativeBlockRootTape block of
    ([] ** tape) => Left (noRootsFromTape tape)
    ((head :: tail) ** tape) => Right (head ** firstRootFromTape tape)
