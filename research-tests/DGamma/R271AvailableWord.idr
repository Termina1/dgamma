module DGamma.R271AvailableWord

import Decidable.Equality
import DGamma.Calculus
import DGamma.R262NativeWord
import DGamma.R271AvailableAt

%default total
%unbound_implicits off

||| Freshness and provisioning check for each actual Root Insert at
||| its own reached cut, without asserting an intervening availability.
public export
0 R271AvailableWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} -> R262NativeWord tape word -> Type
R271AvailableWord nameEq keyEq R262NativeEnd = Unit
R271AvailableWord nameEq keyEq (R262NativeStep {first} {request} _ _ _ _ later) =
  (R271AvailableAt nameEq keyEq first request, R271AvailableWord nameEq keyEq later)
