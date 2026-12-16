module DGamma.CP5L3R47OrdinaryTargetProviderField

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Exactly the targetProviderAgreement telescope of R45 after transporting
||| literal component equality. The targets are computed independently.
public export
0 L3R47OrdinaryTargetProviderField :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (raw : NameBijection name) ->
  (endL, endR : SystemState name key value world error) ->
  (cellL, cellR : Fiber name key value world error) ->
  fiberComponent cellL = fiberComponent cellR -> Type
L3R47OrdinaryTargetProviderField {name} nameEq keyEq raw endL endR
    cellL@(MkFiber component _ _ _ _) cellR@(MkFiber _ _ _ _ _) Refl =
  (viewL, viewR : View name (dependencies (componentDependencies component))) ->
  targetFiber @{nameEq} @{keyEq} cellL (registry endL) = Just viewL ->
  targetFiber @{nameEq} @{keyEq} cellR (registry endR) = Just viewR ->
  ViewRelatedBy raw viewL viewR
