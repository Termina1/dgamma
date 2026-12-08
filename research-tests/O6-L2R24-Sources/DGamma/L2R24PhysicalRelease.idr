module DGamma.L2R24PhysicalRelease

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R19IndexedCore
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor at a physical ordinal of the actual checked trace. The result
||| includes the real pre-state, head and suffix plus the exact cut width.
export
0 locatePhysicalLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (slot : Nat) -> (trace : Transitions first last) -> (label : Action name key value world error) ->
  (0 actual : nativeActionAt slot trace = Just label) ->
  (location : LocatedActionOccurrence label trace ** locatedActionOrdinal location = slot)
locatePhysicalLabel slot NoTransitions label actual = absurd actual
locatePhysicalLabel {first} Z (MoreTransitions (Fired {afterState = mid} ne ke action tag checked) tail) label actual =
  (MkLocatedActionOccurrence first mid NoTransitions (Fired ne ke action tag checked) tail (justInjective actual) Refl ** Refl)
locatePhysicalLabel {first} {last} (S slot) (MoreTransitions step tail) label actual =
  case locatePhysicalLabel slot tail label actual of
    (MkLocatedActionOccurrence source target pre head suffix labelExact split ** width) =>
      (MkLocatedActionOccurrence source target (MoreTransitions step pre) head suffix labelExact
        (cong (MoreTransitions step) split) ** cong S width)

||| The physical prefix's labels are exactly the first `ordinal` labels of
||| the real chain. No independently checked native prefix is compared.
export
0 physicalPrefixLabels : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {label : Action name key value world error} ->
  (loc : LocatedActionOccurrence label trace) ->
  chainWord (beforeActionOccurrence loc) = take (locatedActionOrdinal loc) (chainWord trace)
physicalPrefixLabels loc = trans (prefixAt (beforeActionOccurrence loc) (MoreTransitions (locatedTransition loc) (afterActionOccurrence loc)))
  (cong (\whole => take (locatedActionOrdinal loc) (chainWord whole)) (actionOccurrenceDecomposition loc))
  where
    0 prefixAt : {a, b, c : SystemState name key value world error} ->
      (pre : Transitions a b) -> (rest : Transitions b c) ->
      chainWord pre = take (transitionCount pre) (chainWord (appendTransitions pre rest))
    prefixAt NoTransitions rest = Refl
    prefixAt (MoreTransitions (Fired ne ke action tag checked) tail) rest = cong (action ::) (prefixAt tail rest)

||| Any true release at the head after the actual prefix is a MEMBER of
||| the bounded scan, regardless of earlier hits. No full window equality
||| to a precomputed release list and no suffix observation is needed.
export
0 hitAfterPhysicalPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : Component key value world error) -> (offset, slack : Nat) ->
  (pre : Transitions first before) -> (edge : Transition before afterState) -> (post : Transitions afterState last) ->
  (0 hit : ownChildReleaseStep ne ke root before (transitionAction edge) = True) ->
  Elem (transitionCount pre + offset) (nativeReleaseWindow ne ke root offset (transitionCount pre + S slack)
    (appendTransitions pre (MoreTransitions edge post)))
hitAfterPhysicalPrefix ne ke root offset slack NoTransitions edge post hit = rewrite hit in Here
hitAfterPhysicalPrefix {first} ne ke root offset slack (MoreTransitions e tail) edge post hit =
  observe (ownChildReleaseStep ne ke root first (transitionAction e)) Refl
  where
    0 later : Elem (S (transitionCount tail + offset)) (nativeReleaseWindow ne ke root (S offset)
      (transitionCount tail + S slack) (appendTransitions tail (MoreTransitions edge post)))
    later = replace {p = \n => Elem n (nativeReleaseWindow ne ke root (S offset)
      (transitionCount tail + S slack) (appendTransitions tail (MoreTransitions edge post)))}
      (sym (plusSuccRightSucc (transitionCount tail) offset))
      (hitAfterPhysicalPrefix ne ke root (S offset) slack tail edge post hit)
    0 observe : (seen : Bool) -> (0 eq : ownChildReleaseStep ne ke root first (transitionAction e) = seen) ->
      Elem (transitionCount (MoreTransitions e tail) + offset) (nativeReleaseWindow ne ke root offset
        (transitionCount (MoreTransitions e tail) + S slack)
        (appendTransitions (MoreTransitions e tail) (MoreTransitions edge post)))
    observe False eq = rewrite eq in later
    observe True eq = rewrite eq in There later
