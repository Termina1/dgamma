module DGamma.R259EmptyCursorRefusal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259EmptyCursorRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (0 empty : transitionCount (afterActionOccurrence (actualOccurrence (rootSite packet))) = 0) ->
  r259StepCursor protocol nameEq keyEq root component packet = Left (R259AtEnd empty)
r259EmptyCursorRefusal {protocol} {nameEq} {keyEq} {root} {component} packet empty =
  consume (r259StepCursor protocol nameEq keyEq root component packet) Refl
  where
    0 sameProof : {n, m : Nat} -> (left, right : n = m) -> left = right
    sameProof Refl Refl = Refl

    0 consume : (seen : Either (R259StepRefusal packet) (R259StepAdvance packet)) ->
      r259StepCursor protocol nameEq keyEq root component packet = seen ->
      r259StepCursor protocol nameEq keyEq root component packet = Left (R259AtEnd empty)
    consume (Left (R259AtEnd actual)) observed =
      trans observed (cong (\zeroCount => Left (R259AtEnd zeroCount)) (sameProof actual empty))
    consume (Left (R259AtNeighbor _ _ exact _)) _ =
      case trans (cong transitionCount exact) empty of Refl impossible
    consume (Right step) _ = case trans (cong transitionCount (headExact step)) empty of Refl impossible
