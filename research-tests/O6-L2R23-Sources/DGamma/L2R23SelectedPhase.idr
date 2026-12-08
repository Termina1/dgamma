module DGamma.L2R23SelectedPhase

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
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11WordInventory
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrail
import DGamma.L2R16AnchorTrace
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R20RetireScans
import DGamma.L2R21AlignedBarrier
import DGamma.L2R22Admitted
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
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

||| Once the release scanner's physical bound is reached, even an actual
||| subsequent Remove is outside the observation window.
export
0 releaseScanPastBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 enough : LTE bound offset) -> scanReleaseOrdinals ne ke comp offset bound trail = []
releaseScanPastBound ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) enough = Refl
releaseScanPastBound ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired d1 d2 action tag ok) rest tail) enough =
  rewrite noEarlier bound offset enough in releaseScanPastBound ne ke comp (S offset) bound tail (lteSuccRight enough)
  where
    0 noEarlier : (lower, upper : Nat) -> (0 order : LTE lower upper) -> (upper < lower) = False
    noEarlier Z Z order = Refl
    noEarlier Z (S upper) order = Refl
    noEarlier (S lower) Z order = absurd order
    noEarlier (S lower) (S upper) (LTESucc order) = noEarlier lower upper order

||| Bridge production of the old release list to the native bound-indexed
||| window on the same checked chain. No two availability witnesses are
||| compared and no evaluator is run at replacement states.
export
0 releaseScanFromWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, budget : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  scanReleaseOrdinals ne ke comp offset (offset + budget) trail = nativeReleaseWindow ne ke comp offset budget trace
releaseScanFromWindow ne ke comp offset Z trail = releaseScanPastBound ne ke comp offset (offset + 0) trail
  (replace {p = \bound => LTE bound offset} (sym (plusZeroRightNeutral offset)) reflexive)
releaseScanFromWindow ne ke comp offset (S budget) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
releaseScanFromWindow {name} {key} {world} {error} {value}
  ne ke comp offset (S budget) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired d1 d2 action tag ok) rest tail) =
  consume (ownChildReleaseStep ne ke comp source action) Refl
  where
    0 strictlyBelow : (start, remaining : Nat) -> (start < start + S remaining) = True
    strictlyBelow Z remaining = Refl
    strictlyBelow (S start) remaining = strictlyBelow start remaining
    0 shifted : scanReleaseOrdinals ne ke comp (S offset) (offset + S budget) tail =
      nativeReleaseWindow ne ke comp (S offset) budget rest
    shifted = trans (cong (\c => scanReleaseOrdinals ne ke comp (S offset) c tail) (sym (plusSuccRightSucc offset budget)))
      (releaseScanFromWindow ne ke comp (S offset) budget tail)
    0 consume : (seen : Bool) -> (0 actual : ownChildReleaseStep ne ke comp source action = seen) ->
      scanReleaseOrdinals ne ke comp offset (offset + S budget)
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired d1 d2 action tag ok) rest tail) =
        nativeReleaseWindow {first = source} ne ke comp offset (S budget) (MoreTransitions (Fired {before = source} d1 d2 action tag ok) rest)
    consume False actual = rewrite strictlyBelow offset budget in rewrite actual in shifted
    consume True actual = rewrite strictlyBelow offset budget in rewrite actual in cong (offset ::) shifted

||| Split an actual native history at its full literal prefix, retaining
||| the exact suffix budget and offset. This counts physical edges, not
||| release events or only external inputs.
export
0 releaseWindowAppendExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, extra : Nat) ->
  (front : Transitions first mid) -> (tail : Transitions mid last) ->
  nativeReleaseWindow ne ke comp offset (transitionCount front + extra) (appendTransitions front tail) =
  nativeReleaseWindow ne ke comp offset (transitionCount front) front ++ nativeReleaseWindow ne ke comp (transitionCount front + offset) extra tail
releaseWindowAppendExact ne ke comp offset extra NoTransitions tail = Refl
releaseWindowAppendExact {first} ne ke comp offset extra (MoreTransitions edge later) tail =
  observed (ownChildReleaseStep ne ke comp first (transitionAction edge)) Refl
  where
    0 recurse : nativeReleaseWindow ne ke comp (S offset) (transitionCount later + extra) (appendTransitions later tail) =
      nativeReleaseWindow ne ke comp (S offset) (transitionCount later) later ++
        nativeReleaseWindow ne ke comp (S (transitionCount later + offset)) extra tail
    recurse = trans (releaseWindowAppendExact ne ke comp (S offset) extra later tail)
      (cong (\start => nativeReleaseWindow ne ke comp (S offset) (transitionCount later) later ++
        nativeReleaseWindow ne ke comp start extra tail) (sym (plusSuccRightSucc (transitionCount later) offset)))
    0 observed : (seen : Bool) -> (0 scan : ownChildReleaseStep ne ke comp first (transitionAction edge) = seen) ->
      nativeReleaseWindow ne ke comp offset (S (transitionCount later + extra)) (appendTransitions (MoreTransitions edge later) tail) =
      nativeReleaseWindow ne ke comp offset (S (transitionCount later)) (MoreTransitions edge later) ++
        nativeReleaseWindow ne ke comp (S (transitionCount later + offset)) extra tail
    observed False scan = rewrite scan in recurse
    observed True scan = rewrite scan in cong (offset ::) recurse

||| Root entries depend on native action labels, including the original
||| component value; their physical ordinals count all preceding labels.
public export
labelCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> List (Action name key value world error) -> List (RootCatalogEntry name key world error value)
labelCatalog offset [] = []
labelCatalog offset (action :: rest) = rootCatalogStep offset action (labelCatalog (S offset) rest)

||| Read the actual scanner's catalog from the native word; no metadata
||| pair or dictionary record is compared.
export
0 catalogFromNativeLabels : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (offset : Nat) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  scanRootCatalog offset trail = labelCatalog offset (nativeActionWord trail)
catalogFromNativeLabels offset (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
catalogFromNativeLabels offset (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke a tag check) rest tail) =
  cong (rootCatalogStep offset a) (catalogFromNativeLabels (S offset) tail)
