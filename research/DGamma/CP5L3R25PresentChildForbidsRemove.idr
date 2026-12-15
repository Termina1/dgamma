module DGamma.CP5L3R25PresentChildForbidsRemove

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedDeletedOrchestration
import Decidable.Equality

%default total
%unbound_implicits off

||| A present child is enough to reject an actual parent Remove, without
||| any assertion about the child's support or lifecycle state.
public export
0 l3r25PresentChildForbidsRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (child, parent : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry before) = Just cell -> fiberParent cell = ChildOf parent ->
  (op : Action name key value world error) -> applyAction @{nameEq} @{keyEq} op before = Just (tag, afterState) ->
  Not (op = ORemove parent)
l3r25PresentChildForbidsRemove nameEq keyEq child parent (MkSystemState ambient source) afterState tag
  cell found owned _ raw Refl =
    noChildLookupParentDistinct nameEq parent child cell source
      (removeSourceNoChild (removeSourceView nameEq keyEq parent ambient source tag afterState raw)) found owned
