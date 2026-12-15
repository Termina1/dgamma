module DGamma.R259RunRoot

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259RootRun
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259RunRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (fuel : Nat) -> (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  R259RootRun fuel packet
r259RunRoot protocol nameEq keyEq root component Z packet = R259RunDone
r259RunRoot protocol nameEq keyEq root component (S fuel) packet =
  consume (r259StepCursor protocol nameEq keyEq root component packet) Refl
  where
    0 consume : (seen : Either (R259StepRefusal packet) (R259StepAdvance packet)) ->
      (0 observed : r259StepCursor protocol nameEq keyEq root component packet = seen) -> R259RootRun (S fuel) packet
    consume (Left refusal) observed = R259RunRefused refusal observed
    consume (Right step) observed = R259RunAdvanced step observed (r259RunRoot protocol nameEq keyEq root component fuel (nextRoot step))
