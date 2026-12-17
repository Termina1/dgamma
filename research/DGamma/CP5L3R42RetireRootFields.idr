module DGamma.CP5L3R42RetireRootFields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5L3R42MarkRetired
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Retire only flips the bit of the present root incarnation, if any.
public export
0 l3r42RetireRootFields :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)) =
  l3r42MarkRetired (l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)))
l3r42RetireRootFields {name} {key} {world} {error} {value} nameEq keyEq actor
    (MkSystemState ambient source) afterState tag raw =
  case retireSuccessView nameEq keyEq actor ambient source tag afterState raw of
    MkRetireSuccessView old found => trans
      (cong l3r42RootProjection (lookupReplacedFiber @{nameEq} actor old (retireFiber old) source found))
      (trans (cellLaw old) (cong (l3r42MarkRetired . l3r42RootProjection) (sym found)))
  where
    0 cellLaw : (cell : Fiber name key value world error) ->
      l3r42RootProjection (Just (retireFiber cell)) = l3r42MarkRetired (l3r42RootProjection (Just cell))
    cellLaw (MkFiber _ Root _ _ _) = Refl
    cellLaw (MkFiber _ (ChildOf _) _ _ _) = Refl
