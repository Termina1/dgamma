module DGamma.L2R60OwnerEffectShape

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Exact pointwise forms of the total owner-local maps supported by this
||| fixture. Overwrite stores a fixed complete table, not a row evaluator.
||| A yielded inverse's table may depend on its already captured origin.
public export
data OwnerEffectShape : (actor : Nat) -> PartialEffectMap Nat Bool (\_ => Unit) Unit -> Type where
  KeepsEffect : {actor : Nat} -> {map : PartialEffectMap Nat Bool (\_ => Unit) Unit} ->
    (0 keeps : (state : EffectState Nat Bool (\_ => Unit) Unit) -> map state = Just state) ->
    OwnerEffectShape actor map
  OverwritesEffect : {actor : Nat} -> {map : PartialEffectMap Nat Bool (\_ => Unit) Unit} ->
    (table : CoeffectContext Bool (\_ => Unit)) ->
    (0 writes : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      map state = Just (setEffectTable @{fst fixtureDictionaries} actor table state)) ->
    OwnerEffectShape actor map
