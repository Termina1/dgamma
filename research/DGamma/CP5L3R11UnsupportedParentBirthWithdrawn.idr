module DGamma.CP5L3R11UnsupportedParentBirthWithdrawn

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R11CanonicalBirthParentSupported
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| If the original parent is unsupported, the accepted canonical accounting
||| must withdraw the exact original generated stamp. Its nonwithdrawal arm
||| would give a native canonical birth with that same parent and component.
public export
0 l3r11UnsupportedParentBirthWithdrawn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component original) ->
  (0 unsupported : isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent finalState = True -> Void) ->
  Elem (registrationGeneration birth) (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))
l3r11UnsupportedParentBirthWithdrawn nameEq keyEq protocol capital birth unsupported =
  case originalRegistrationAccounted (canonicalRegistrationTree (canonicalSchedule capital)) birth of
    Left withdrawn => withdrawn
    Right (canonicalBirth ** _) =>
      void (unsupported (l3r11CanonicalBirthParentSupported nameEq keyEq protocol capital canonicalBirth))
