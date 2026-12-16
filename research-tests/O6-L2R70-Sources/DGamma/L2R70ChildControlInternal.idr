module DGamma.L2R70ChildControlInternal

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The actual source lookup decides whether a retire/remove is external.
||| A non-root child cannot be made external by changing its owner name.
export
0 childControlInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {0 start, end : SystemState name key value world error} ->
  (edge : Transition start end) -> (child, owner : name) ->
  (row : Fiber name key value world error) -> (0 read : lookupFiber @{ne} child (registry start) = Just row) ->
  (0 parent : fiberParent row = ChildOf owner) ->
  (0 control : Either (transitionAction edge = ORetire child) (transitionAction edge = ORemove child)) ->
  RootOrchestrationStep ne edge -> Void
childControlInternal ne edge child owner row read parent control ext = consume ext control
  where
    0 distinct : ChildOf owner = Root -> Void
    distinct Refl impossible

    0 sameRow : {0 other : Fiber name key value world error} -> {0 n : name} ->
      (0 at : child = n) -> (0 found : lookupFiber @{ne} n (registry start) = Just other) ->
      (0 rooted : fiberParent other = Root) -> Void
    sameRow Refl found rooted = distinct
      (trans (sym parent) (trans (cong fiberParent (justInjective (trans (sym read) found))) rooted))

    0 consume : RootOrchestrationStep ne edge ->
      (0 observed : Either (transitionAction edge = ORetire child) (transitionAction edge = ORemove child)) -> Void
    consume (RootInsertStep label) (Left actual) = case trans (sym actual) label of Refl impossible
    consume (RootInsertStep label) (Right actual) = case trans (sym actual) label of Refl impossible
    consume (RootRetireStep _ found rooted label) (Left actual) = sameRow (cong actionOwner (trans (sym actual) label)) found rooted
    consume (RootRetireStep _ _ _ label) (Right actual) = case trans (sym actual) label of Refl impossible
    consume (RootRemoveStep _ _ _ label) (Left actual) = case trans (sym actual) label of Refl impossible
    consume (RootRemoveStep _ found rooted label) (Right actual) = sameRow (cong actionOwner (trans (sym actual) label)) found rooted
