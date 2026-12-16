module DGamma.CP5L3R42InternalOwnerFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5L3R42InsertRootFields
import DGamma.CP5L3R42LifecycleRootFrame
import DGamma.CP5L3R42MarkRetired
import DGamma.CP5L3R42NonRootProjected
import DGamma.CP5L3R42RemoveRootFields
import DGamma.CP5L3R42RetireRootFields
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Internal steps at their own key: child insertion is absent on both
||| projections, child Retire/Remove use the actual source-parent refutation,
||| and lifecycle actions leave the static projection unchanged.
public export
0 l3r42InternalOwnerFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (edge : Transition before afterState) -> (action : Action name key value world error) ->
  transitionAction edge = action -> Not (RootOrchestrationStep nameEq edge) ->
  (tag : RuleTag) -> applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry afterState)) =
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before))
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (OInsert actor Root component) exact notRoot tag raw =
  void (notRoot (RootInsertStep exact))
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (OInsert actor (ChildOf parent) component) exact notRoot tag raw =
  case l3r42InsertRootFields nameEq keyEq actor (ChildOf parent) component before afterState tag raw of
    (absent, fresh) => trans fresh (sym absent)
l3r42InternalOwnerFrame nameEq keyEq (MkSystemState ambient source) afterState edge (ORetire actor) exact notRoot tag raw =
  case retireSuccessView nameEq keyEq actor ambient source tag afterState raw of
    MkRetireSuccessView cell found => preserve (l3r42NonRootProjected nameEq actor (MkSystemState ambient source) cell found
        (\root => notRoot (RootRetireStep cell found root exact)))
      (l3r42RetireRootFields nameEq keyEq actor (MkSystemState ambient source) _ ORetireTag raw)
  where
    0 preserve : {payload : Type} -> {beforeFields, afterFields : Maybe (payload, Bool)} ->
      beforeFields = Nothing -> afterFields = l3r42MarkRetired beforeFields -> afterFields = beforeFields
    preserve Refl target = target
l3r42InternalOwnerFrame nameEq keyEq (MkSystemState ambient source) afterState edge (ORemove actor) exact notRoot tag raw =
  case removeSuccessView nameEq keyEq actor ambient source tag afterState raw of
    MkRemoveSuccessView cell found _ _ => trans
      (l3r42RemoveRootFields nameEq keyEq actor (MkSystemState ambient source) _ ORemoveTag raw)
      (sym (l3r42NonRootProjected nameEq actor (MkSystemState ambient source) cell found
        (\root => notRoot (RootRemoveStep cell found root exact))))
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (LBegin actor) _ _ tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LBegin actor) Refl before afterState tag raw
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (LAdvance actor) _ _ tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LAdvance actor) Refl before afterState tag raw
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (LDivert actor) _ _ tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LDivert actor) Refl before afterState tag raw
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (LLeave actor) _ _ tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LLeave actor) Refl before afterState tag raw
l3r42InternalOwnerFrame nameEq keyEq before afterState edge (LUnload actor) _ _ tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LUnload actor) Refl before afterState tag raw
