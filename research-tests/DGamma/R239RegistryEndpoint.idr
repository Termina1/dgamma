module DGamma.R239RegistryEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionCommuteCore
import DGamma.R230EmptyNeighborFinish
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A distinct replacement does not touch the actual prepended head.
||| This is an ordered-list statement, not extensional map equality.
public export
0 r239ReplaceDistinctHead : {name : Type} -> {value : name -> Type} ->
  (nameEq : DecEq name) -> (actor, root : name) -> Not (actor = root) ->
  (changed : value actor) -> (fresh : value root) -> (rows : List (Binding name value)) ->
  replaceEntries @{nameEq} actor changed (Bind root fresh :: rows) =
  Bind root fresh :: replaceEntries @{nameEq} actor changed rows
r239ReplaceDistinctHead {name} {value} nameEq actor root foreign changed fresh rows =
  observe (decEq @{nameEq} actor root) Refl
  where
    0 observe : (tested : Dec (actor = root)) -> decEq @{nameEq} actor root = tested ->
      replaceEntries @{nameEq} actor changed (Bind root fresh :: rows) =
      Bind root fresh :: replaceEntries @{nameEq} actor changed rows
    observe (Yes same) _ = void (foreign same)
    observe (No _) observed = rewrite observed in Refl

||| The two same-actor updates (Begin and Finish) both commute past the
||| distinct root head in the concrete representation's ordered bindings.
public export
0 r239FinishInsertBindings : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor, root : name) -> Not (actor = root) ->
  (newRoot, reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (view : View name (dependencies (componentDependencies reader))) ->
  (source : Registry name key value world error) ->
  (0 absent : lookupFiber @{nameEq} root source = Nothing) ->
  bindings (neighborFinishRegistry nameEq actor reader parent table view
    (insertBinding @{nameEq} root (freshFiber newRoot Root) source absent)) =
  Bind root (freshFiber newRoot Root) :: bindings (neighborFinishRegistry nameEq actor reader parent table view source)
r239FinishInsertBindings {name} {key} {world} {error} {value} nameEq actor root distinct newRoot reader parent table view source absent =
  trans (replaceBindingRuntimeBindings nameEq actor active openInserted)
    (trans (cong (replaceEntries @{nameEq} actor active) openCommute)
      (trans (r239ReplaceDistinctHead nameEq actor root distinct active insertedFiber (bindings openSource))
        (cong (Bind root insertedFiber ::) (sym (replaceBindingRuntimeBindings nameEq actor active openSource)))))
  where
    0 insertedFiber : Fiber name key value world error
    insertedFiber = freshFiber newRoot Root
    0 active : Fiber name key value world error
    active = MkFiber reader parent False table (Active id view)
    0 reloading : Fiber name key value world error
    reloading = MkFiber reader parent False table (Reloading (componentProgram reader) id view)
    0 insertedReg : Registry name key value world error
    insertedReg = insertBinding @{nameEq} root insertedFiber source absent
    0 openSource : Registry name key value world error
    openSource = neighborOpenRegistry nameEq actor reader parent table view source
    0 openInserted : Registry name key value world error
    openInserted = neighborOpenRegistry nameEq actor reader parent table view insertedReg
    0 openCommute : bindings openInserted = Bind root insertedFiber :: bindings openSource
    openCommute = trans (replaceBindingRuntimeBindings nameEq actor reloading insertedReg)
      (trans (cong (replaceEntries @{nameEq} actor reloading)
        (insertBindingRuntimeBindings nameEq root insertedFiber source absent))
        (trans (r239ReplaceDistinctHead nameEq actor root distinct reloading insertedFiber (bindings source))
          (cong (Bind root insertedFiber ::) (sym (replaceBindingRuntimeBindings nameEq actor reloading source)))))

||| Same ambient world and exact ordered rows. Does not identify intrinsic
||| uniqueness certificates or assert equality of two state terms.
public export
record R239EndpointAgreement
  {name, key, world, error : Type} {value : key -> Type}

  (left, right : SystemState name key value world error) where
  constructor MkR239EndpointAgreement
  0 sameAmbient : worldState left = worldState right
  0 sameOrderedRows : bindings (registry left) = bindings (registry right)

||| Every old lookup agrees, including its whole dependent fiber/table.
public export
0 r239AgreementLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (wanted : name) ->
  {left, right : SystemState name key value world error} -> R239EndpointAgreement left right ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} wanted (registry left) = lookupFiber {name} {key} {value} {world} {error} @{nameEq} wanted (registry right)
r239AgreementLookup nameEq wanted {left = MkSystemState _ (MkCoeffectContext rowsX _)}
  {right = MkSystemState _ (MkCoeffectContext rowsY _)} proofRows =
  cong (lookupEntries @{nameEq} wanted) (sameOrderedRows proofRows)

||| Exact world and whole pointwise fibers imply the production endpoint
||| effect/control relation without any equality of registry certificates.
public export
0 r239EndpointSystemEquivalent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (left, right : SystemState name key value world error) -> R239EndpointAgreement left right ->
  SystemEquivalent name key world error value nameEq keyEq left right
r239EndpointSystemEquivalent {name} {key} {world} {error} {value} nameEq keyEq left right agrees =
  MkSystemEquivalent (MkEffectStateRelated (sameAmbient agrees)
    (\selected => trans (tableReads left selected _ Refl)
      (trans (cong tableBindings (r239AgreementLookup nameEq selected agrees)) (sym (tableReads right selected _ Refl)))))
    (MkControlEquivalent (\n => replace {p = FiberControlMaybeRelated (lookupFiber {name} {key} {value} {world} {error} @{nameEq} n (registry left))}
      (r239AgreementLookup nameEq n agrees) (fiberControlMaybeReflexive (lookupFiber {name} {key} {value} {world} {error} @{nameEq} n (registry left)))))
  where
    0 tableBindings : Maybe (Fiber name key value world error) -> List (Binding key value)
    tableBindings Nothing = []
    tableBindings (Just fiber) = bindings (ownedValues (fiberTable fiber))

    0 tableReads : (state : SystemState name key value world error) -> (selected : name) ->
      (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry state) = observed ->
      bindings (effectTables (projectEffectState @{nameEq} state) selected) = tableBindings observed
    tableReads state selected Nothing readIt = rewrite readIt in Refl
    tableReads state selected (Just fiber) readIt = rewrite readIt in Refl
