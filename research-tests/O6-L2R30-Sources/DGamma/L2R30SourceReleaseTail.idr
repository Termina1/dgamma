module DGamma.L2R30SourceReleaseTail

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A concrete shared key gives a positive release observation on its own
||| actual source binding. Neither an ownership label nor retirement alone
||| is enough to infer this test.
export
0 observedDeclaredChildRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) -> (component : Component key value world error) ->
  (source : SystemState name key value world error) -> (fiber : Fiber name key value world error) -> (shared : key) ->
  (0 actual : lookupFiber @{ne} child (registry source) = Just fiber) -> (0 parent : fiberParent fiber = ChildOf owner) ->
  (0 left : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  (0 right : Elem shared (dependencies (componentProvisions component))) ->
  ownChildReleaseStep ne ke component source (ORemove child) = True
observedDeclaredChildRelease ne ke owner child component source fiber shared actual parent left right =
  rewrite actual in rewrite parent in
    anyMappedMember id (\item => elemDec @{ke} item (dependencies (componentProvisions component)))
      (dependencies (componentProvisions (fiberComponent fiber))) shared (elemMap id left)
      (seen (elemDec @{ke} shared (dependencies (componentProvisions component))) Refl)
  where
    0 seen : (bit : Bool) -> (0 observation : elemDec @{ke} shared (dependencies (componentProvisions component)) = bit) -> bit = True
    seen False observation = absurd (elemDecFalseNotElem @{ke} shared (dependencies (componentProvisions component)) observation right)
    seen True observation = Refl

||| Native trail of a literal owned prefix followed by an identified final
||| checked edge. No forced classification is built into this view.
public export
0 endingEdgeTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, source, after : SystemState name key value world error} ->
  (pre : Transitions initial source) -> (edge : Transition source after) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions pre (MoreTransitions edge NoTransitions))
endingEdgeTrail {source} {after} pre edge = appendAvailability (nativeTrailOfChain pre)
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source edge NoTransitions
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd after))

||| An authentic accepted release at the physical last edge actually enters
||| the bounded key scan for the immediate next root. No upper-bound oracle.
export
0 physicalLastReleaseHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {initial, source, after : SystemState name key value world error} ->
  (pre : Transitions initial source) -> (edge : Transition source after) ->
  (0 accepted : ownChildReleaseStep ne ke comp source (transitionAction edge) = True) ->
  Elem (transitionCount pre) (scanReleaseOrdinals ne ke comp 0 (S (transitionCount pre)) (endingEdgeTrail pre edge))
physicalLastReleaseHit {name} {key} {world} {error} {value} ne ke comp {source} {after} pre (Fired sourceNe sourceKe action tag checked) accepted =
  replace {p = Elem (transitionCount pre)} (sym (trans
    (snd (retireNativeScanAppend ne ke comp 0 (S (transitionCount pre)) (nativeTrailOfChain pre) one))
    (cong (scanReleaseOrdinals ne ke comp 0 (S (transitionCount pre)) (nativeTrailOfChain pre) ++) (trans
      (cong (\off => scanReleaseOrdinals ne ke comp off (S (transitionCount pre)) one) (plusZeroRightNeutral (transitionCount pre))) exact))))
    (rightHead (scanReleaseOrdinals ne ke comp 0 (S (transitionCount pre)) (nativeTrailOfChain pre)))
  where
    0 one : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = source} {afterState = after} sourceNe sourceKe action tag checked) NoTransitions)
    one = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) NoTransitions
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd after)
    0 ltNext : (n : Nat) -> (n < S n) = True
    ltNext Z = Refl
    ltNext (S n) = ltNext n
    0 exact : scanReleaseOrdinals ne ke comp (transitionCount pre) (S (transitionCount pre)) one = [transitionCount pre]
    exact = rewrite ltNext (transitionCount pre) in rewrite accepted in Refl
    0 rightHead : (xs : List Nat) -> Elem (transitionCount pre) (xs ++ [transitionCount pre])
    rightHead [] = Here
    rightHead (_ :: tail) = There (rightHead tail)

||| The actual native trace to just before the release, retaining the
||| opened activation and every checked own child control.
public export
0 beforeEpisodeRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {comp : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  Transitions initial (beforeRemove episode)
beforeEpisodeRelease episode = appendTransitions (priorToBegin episode)
  (MoreTransitions (beginTransition (checkedBegin episode)) (beforeRelease episode))

||| The located CP3 attachment and anchor family refer to one exact run
||| and one checked availability view. This is not CanonicalInputPlacement
||| for arbitrary mixed-block traces.
public export
record RootTailAttachment (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name)
  {initial, final : SystemState name key value world error} (run : Transitions initial final) where
  constructor MkRootTailAttachment
  reachedTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run
  releaseCut : Nat
  0 inheritedCut : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 reachedTrail)) ->
    (0 afterSeed : (releaseCut <= catalogOrdinal entry) = True) ->
    anchorOf ne ke reachedTrail (catalogOrdinal entry) = Just releaseCut
  0 productionTailBlock : LocatedOpenEpisodeBlock name key world error value ne ke owner run
