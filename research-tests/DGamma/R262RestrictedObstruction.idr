module DGamma.R262RestrictedObstruction

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ExteriorViolation
import Decidable.Equality

%default total
%unbound_implicits off

||| Refusal of the restricted block at these two exact cuts. The refusal
||| is not a verdict on any longer core or on attachment of the next root.
public export
data R262RestrictedObstruction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) -> {initial, left, right, final : SystemState name key value world error} ->
  Transitions initial left -> Transitions right final -> Type where
  R262EarlierLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} -> {initial, left, right, final : SystemState name key value world error} ->
    {earlier : Transitions initial left} -> {later : Transitions right final} ->
    (0 hit : R262ExteriorViolation owner earlier) -> R262RestrictedObstruction nameEq owner earlier later
  R262LaterLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} -> {initial, left, right, final : SystemState name key value world error} ->
    {earlier : Transitions initial left} -> {later : Transitions right final} ->
    (0 hit : R262ExteriorViolation owner later) -> R262RestrictedObstruction nameEq owner earlier later
  R262FinalUnsupported : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} -> {initial, left, right, final : SystemState name key value world error} ->
    {earlier : Transitions initial left} -> {later : Transitions right final} ->
    (0 inactive : supportedActiveAt @{nameEq} owner final = False) -> R262RestrictedObstruction nameEq owner earlier later
