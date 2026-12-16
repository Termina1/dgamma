module DGamma.CP5PrintedSimeq

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Effects
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| The split used to evaluate a paper state map: the registry supplies
||| all control fields, but its stored tables are shadowed by the runtime
||| tables. The same control can be probed with arbitrary runtime tables.
public export
record PrintedState (name, key : Type) (value : key -> Type) (world, error : Type) where
  constructor MkPrintedState
  printedRegistry : Registry name key value world error
  printedEffects : EffectState name key value world

public export
firstPresent : {a : Type} -> Maybe a -> Maybe a -> Maybe a
firstPresent (Just found) _ = Just found
firstPresent Nothing next = next

public export
activeLookup : {a : Type} -> Bool -> Maybe a -> Maybe a
activeLookup True item = item
activeLookup False _ = Nothing

||| Def. 45's coeffect projection, with the owned table at each Active
||| fiber read from the effect half. As for `activeCoeffectsFrom`, on an
||| extraneous duplicate key the tail binding takes precedence.
public export
printedLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (k : key) ->
  EffectState name key value world ->
  List (Binding name (FiberAt name key value world error)) -> Maybe (value k)
printedLookup keyEq k effects [] = Nothing
printedLookup keyEq k effects (Bind n fiber :: rest) =
  firstPresent (printedLookup keyEq k effects rest)
    (activeLookup (isActive (fiberLifecycle fiber)) (lookupBinding @{keyEq} k (effectTables effects n)))

||| Def. 33 observes presence and the key's own equivalence. Equation (53)
||| additionally keeps the registry domain and every control field.
||| No equality of ambient states or ordered tables occurs in this relation.
public export
record PrintedSimeq (name, key : Type) (value : key -> Type) (world, error : Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (values : (k : key) -> Equivalence (value k))
  (left, right : PrintedState name key value world error) where
  constructor MkPrintedSimeq
  0 printedControls : ControlEquivalent name key world error value nameEq
    (MkSystemState (effectAmbient (printedEffects left)) (printedRegistry left))
    (MkSystemState (effectAmbient (printedEffects right)) (printedRegistry right))
  0 printedCoeffects : (k : key) -> MaybeRelated (value k) (relation (values k))
    (printedLookup {error} keyEq k (printedEffects left) (bindings (printedRegistry left)))
    (printedLookup {error} keyEq k (printedEffects right) (bindings (printedRegistry right)))

public export
printedStateEquivalence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (values : (k : key) -> Equivalence (value k)) -> Equivalence (PrintedState name key value world error)
printedStateEquivalence {name} {key} {world} {error} {value} nameEq keyEq values =
  MkEquivalence (PrintedSimeq name key value world error nameEq keyEq values)
    (\state => MkPrintedSimeq
      (MkControlEquivalent (\n => fiberControlMaybeReflexive
        (lookupFiber @{nameEq} {key} {value} {world} {error} n (printedRegistry state))))
      (\k => maybeRelatedRefl (values k) _))
    (\seen => MkPrintedSimeq
      (MkControlEquivalent (\n => fiberControlMaybeSymmetric
        (controlPointwise (printedControls seen) n)))
      (\k => maybeRelatedSym (values k) (printedCoeffects seen k)))
    (\left, right => MkPrintedSimeq
      (MkControlEquivalent (\n => fiberControlMaybeTransitive
        (controlPointwise (printedControls left) n) (controlPointwise (printedControls right) n)))
      (\k => maybeRelatedTrans (values k) (printedCoeffects left k) (printedCoeffects right k)))

0 sameLookups : {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (k : key) -> (left, right : EffectState name key value world) ->
  (rows : (n : name) -> bindings (effectTables left n) = bindings (effectTables right n)) ->
  (fibers : List (Binding name (FiberAt name key value world error))) ->
  printedLookup {error} keyEq k left fibers = printedLookup {error} keyEq k right fibers
sameLookups keyEq k left right rows [] = Refl
sameLookups {error} keyEq k left right rows (Bind n fiber :: rest) =
  cong2 firstPresent (sameLookups {error} keyEq k left right rows rest)
    (cong (activeLookup (isActive (fiberLifecycle fiber)))
      (rowLookup keyEq k (effectTables left n) (effectTables right n) (rows n)))
  where
    0 rowLookup : (keyEq : DecEq key) -> (k : key) -> (x, y : CoeffectContext key value) ->
      bindings x = bindings y -> lookupBinding @{keyEq} k x = lookupBinding @{keyEq} k y
    rowLookup keyEq k (MkCoeffectContext entries _) (MkCoeffectContext other _) exact =
      cong (lookupEntries @{keyEq} k) exact

||| Exact equality of rows is sufficient but not required for Def. 33.
||| This introduction lemma does not ask that the ambient outputs agree.
export
0 printedSimeqFromRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (values : (k : key) -> Equivalence (value k)) ->
  (fibers : Registry name key value world error) -> (left, right : EffectState name key value world) ->
  ((n : name) -> bindings (effectTables left n) = bindings (effectTables right n)) ->
  PrintedSimeq name key value world error nameEq keyEq values
    (MkPrintedState fibers left) (MkPrintedState fibers right)
printedSimeqFromRows {name} {key} {world} {error} {value} nameEq keyEq values fibers left right rows =
  MkPrintedSimeq
    (MkControlEquivalent (\n => fiberControlMaybeReflexive
      (lookupFiber @{nameEq} {key} {value} {world} {error} n fibers)))
    (\k => rewrite sameLookups {error} keyEq k left right rows (bindings fibers) in
      maybeRelatedRefl (values k) _)
