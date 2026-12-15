module DGamma.R264RegistrationRow

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Registration readback of an exact checked transition, including the
||| before absence and newly inserted row at the very next state.
public export
record R264RegistrationRow
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  (registered : name) (parent : Parent name) (component : Component key value world error)
  {before, next : SystemState name key value world error} (edge : Transition before next) where
  constructor MkR264RegistrationRow
  0 registrationRequest : transitionAction edge = OInsert registered parent component
  0 registrationTag : transitionTag edge = OInsertTag
  0 registrationChecked : checkedApplyAction @{nameEq} @{keyEq}
    (OInsert registered parent component) before = Just (transitionTag edge, next)
  0 registrationAbsent : lookupFiber @{nameEq} {name} {key} {value} {world} {error}
    registered (registry before) = Nothing
  0 registrationInserted : lookupFiber @{nameEq} {name} {key} {value} {world} {error}
    registered (registry next) = Just (freshFiber component parent)
