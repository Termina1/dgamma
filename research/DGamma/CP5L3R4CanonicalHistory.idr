module DGamma.CP5L3R4CanonicalHistory

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Sorting does not change the original-coordinate withdrawal stamps.
||| Use the sealed schedule equality and this exact accounting's field.
export
0 l3r4CanonicalWithdrawalsExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)) =
  endpointWithdrawnGenerations (cumulativeEndpoint (capitalReduction capital))
l3r4CanonicalWithdrawalsExact
  (MkIndependentCanonicalSchedule premises reduction ordering sorted supportTransport accounting _ Refl classified) =
    accountedWithdrawnExact accounting
