module DGamma.CP5L3R54NativeSeedEmpty

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R54LastOpeningOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual R48 Begin table on its own original tape. The empty
||| context is obtained from the observed entries and UniqueNil, not from
||| proof irrelevance of uniqueness certificates for arbitrary contexts.
public export
0 l3r54NativeSeedEmpty :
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
  TraceIndependent name key world error value keyEq tape ->
  ownedValues (nativeSeedTable body) = emptyContext
l3r54NativeSeedEmpty {key} {value} {nameEq} {keyEq} {actor} {component} {parent} body empty aligned independent =
  context (ownedValues (nativeSeedTable body))
    (trans (sym (cong bindings (projectedActorTable nameEq actor (openingPreStart (nativeOpening body))
      (MkFiber component parent False (nativeSeedTable body) (Inactive Nothing)) (nativeOpeningSource body))))
      (l3r54LastOpeningOwnEntries nameEq keyEq actor (nativeOpening body) empty aligned independent))
  where
    0 context : (observed : CoeffectContext key value) -> bindings observed = [] -> observed = emptyContext
    context (MkCoeffectContext [] UniqueNil) _ = Refl
    context (MkCoeffectContext (_ :: _) _) eqn = case eqn of _ impossible
