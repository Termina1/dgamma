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
