module DGamma.CP5L3R42NativeRootEdit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R42ApplyRootEdit
import DGamma.CP5L3R42ExternalRootEdit
import DGamma.CP5L3R42ForeignRootFrame
import DGamma.CP5L3R42InsertRootFields
import DGamma.CP5L3R42LifecycleRootFrame
import DGamma.CP5L3R42RemoveRootFields
import DGamma.CP5L3R42RetireRootFields
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootEdit
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The edit at one key is exactly the static projection of one native
||| edge. On the external spine the caller supplies the checked root match.
public export
0 l3r42NativeRootEdit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (action : Action name key value world error) -> (own : Dec (selected = actionOwner action)) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)) =
  l3r42ApplyRootEdit id (l3r42ExternalRootEdit action own)
    (l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)))
l3r42NativeRootEdit nameEq keyEq selected action (No other) before afterState tag raw =
  l3r42ForeignRootFrame nameEq keyEq selected action other before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (OInsert actor Root component) (Yes Refl) before afterState tag raw =
  snd (l3r42InsertRootFields nameEq keyEq actor Root component before afterState tag raw)
l3r42NativeRootEdit nameEq keyEq _ (OInsert actor (ChildOf parent) component) (Yes Refl) before afterState tag raw =
  case l3r42InsertRootFields nameEq keyEq actor (ChildOf parent) component before afterState tag raw of
    (absent, fresh) => trans fresh (sym absent)
l3r42NativeRootEdit nameEq keyEq _ (ORetire actor) (Yes Refl) before afterState tag raw =
  l3r42RetireRootFields nameEq keyEq actor before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (ORemove actor) (Yes Refl) before afterState tag raw =
  l3r42RemoveRootFields nameEq keyEq actor before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (LBegin actor) (Yes Refl) before afterState tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LBegin actor) Refl before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (LAdvance actor) (Yes Refl) before afterState tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LAdvance actor) Refl before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (LDivert actor) (Yes Refl) before afterState tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LDivert actor) Refl before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (LLeave actor) (Yes Refl) before afterState tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LLeave actor) Refl before afterState tag raw
l3r42NativeRootEdit nameEq keyEq _ (LUnload actor) (Yes Refl) before afterState tag raw =
  l3r42LifecycleRootFrame nameEq keyEq (LUnload actor) Refl before afterState tag raw
