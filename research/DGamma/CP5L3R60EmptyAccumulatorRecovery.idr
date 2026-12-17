module DGamma.CP5L3R60EmptyAccumulatorRecovery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryAccumulator
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The Begin identity accumulator recovers at the common actual empty
||| origin: its mandatory row normalization cannot change an empty table.
public export
0 l3r60EmptyAccumulatorRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (provision : CoeffectSpec key) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (accumulatorRuntimeEffectMap {provision} nameEq keyEq actor (\input => input) (projectEffectState @{nameEq} initial))
    (Just (projectEffectState @{nameEq} initial))
l3r60EmptyAccumulatorRecovery {name} {key} {world} {error} {value} nameEq keyEq actor provision (MkSystemState ambient (MkCoeffectContext entries unique)) empty =
  case empty of
    Refl => emptyRows ambient unique
  where
    0 emptyRows : (point : world) -> (0 keys : UniqueKeys {key = name} []) ->
      PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
        (accumulatorRuntimeEffectMap {provision} nameEq keyEq actor (\input => input)
          (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState point (MkCoeffectContext [] keys)))))
        (Just (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState point (MkCoeffectContext [] keys)))))
    emptyRows point UniqueNil = actorNormalizationAtOwnedTable nameEq keyEq actor provision emptyOwned
      (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState point (MkCoeffectContext [] UniqueNil)))) Refl
