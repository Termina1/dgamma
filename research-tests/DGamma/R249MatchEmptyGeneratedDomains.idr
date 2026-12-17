module DGamma.R249MatchEmptyGeneratedDomains

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import Decidable.Equality

%default total
%unbound_implicits off

||| All ten fields of exact A9 follow when both indexed physical domains
||| are empty. No equality or transport claim about possible packets is used.
public export
0 r249MatchEmptyGeneratedDomains :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (map : RegistrationGenerationBijection name) ->
  (LocatedGeneratedOrchestration name key world error value nameEq left -> Void) ->
  (LocatedGeneratedOrchestration name key world error value nameEq right -> Void) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right map
r249MatchEmptyGeneratedDomains map noLeft noRight = MkGeneratedOrchestrationMatched
  (\packet => void (noLeft packet)) (\packet => void (noRight packet))
  (\packet => void (noLeft packet)) (\packet => void (noLeft packet))
  (\packet => void (noRight packet)) (\packet => void (noRight packet))
  (\packet => void (noLeft packet)) (\packet => void (noRight packet))
  (\earlier, later, ordered => void (noLeft earlier))
  (\earlier, later, ordered => void (noRight earlier))
