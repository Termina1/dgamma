module DGamma.CP5L3R38ProtocolAtYield

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the protocol index of a genuine yield witness, without reducing the
||| witness or constructing a new protocol.
public export
0 l3r38ProtocolAtYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {parent : name} ->
  {child : Component key value world error} ->
  {state : SystemState name key value world error} ->
  (0 yielded : ParentRegistrationYield protocol nameEq parent child state) ->
  RegistrationProtocol key value world error
l3r38ProtocolAtYield {protocol} _ = protocol
