module DGamma.CP5L3R15TerminalAvailability

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The terminal cut of an actual prefix crosses no edge. Its compatibility
||| therefore needs exactly the declaration guard at the prefix endpoint.
public export
0 l3r15TerminalAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  (earlier : Transitions first end) ->
  rootDeclaredProvisionsFree name key world error value keyEq component end = True ->
  (trail : AvailabilityTrace name key world error value earlier **
    rootCutCompatible name key world error value nameEq keyEq component (transitionCount earlier) trail = True)
l3r15TerminalAvailability {end} nameEq keyEq component NoTransitions available =
  (AvailabilityEnd end ** available)
l3r15TerminalAvailability {first} nameEq keyEq component (MoreTransitions step rest) available =
  case l3r15TerminalAvailability nameEq keyEq component rest available of
    (trail ** compatible) => (AvailabilityStep first step rest trail ** compatible)
