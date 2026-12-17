module DGamma.CP5ReachedNativeSeed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual R48 Begin table on its own original tape. The empty
||| context is obtained from the observed entries and UniqueNil, not from
||| proof irrelevance of uniqueness certificates for arbitrary contexts.
export
0 reachedNativeSeedEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceNoAmbientWrites tape ->
  ownedValues (nativeSeedTable body) = emptyContext
reachedNativeSeedEmpty {key} {value} {nameEq} {keyEq} {actor} {component} {parent} body empty aligned silent =
  context (ownedValues (nativeSeedTable body))
    (trans (sym (cong bindings (projectedActorTable nameEq actor (openingPreStart (nativeOpening body))
      (MkFiber component parent False (nativeSeedTable body) (Inactive Nothing)) (nativeOpeningSource body))))
      (reachedLastOpeningOwnEntries nameEq keyEq actor (nativeOpening body) empty aligned silent))
  where
    0 context : (observed : CoeffectContext key value) -> bindings observed = [] -> observed = emptyContext
    context (MkCoeffectContext [] UniqueNil) _ = Refl
    context (MkCoeffectContext (_ :: _) _) eqn = case eqn of _ impossible
