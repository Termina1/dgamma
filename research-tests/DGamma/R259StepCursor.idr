module DGamma.R259StepCursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259PairRefusal
import DGamma.R259RootCrossing
import DGamma.R259TryRootSite
import DGamma.R259ConsumeRootAttempt
import DGamma.R259AdvanceRoot
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259StepCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  Either (R259StepRefusal packet) (R259StepAdvance packet)
r259StepCursor {name} {key} {world} {error} {value} protocol nameEq keyEq root component packet =
  r259ConsumeRootAttempt (r259TryRootSite protocol nameEq keyEq (cursorTrace (rootCursor packet))
    (cursorBundle (rootCursor packet)) root component (rootSite packet)) (\empty => Left (R259AtEnd empty)) handlePair
  where
    0 handlePair : {last : SystemState name key value world error} ->
      (right : Transition (actionAfterState (actualOccurrence (rootSite packet))) last) ->
      (rest : Transitions last (cursorFinal (rootCursor packet))) ->
      (0 headExact : MoreTransitions right rest = afterActionOccurrence (actualOccurrence (rootSite packet))) ->
      Either (R259PairRefusal nameEq keyEq (actionBeforeState (actualOccurrence (rootSite packet))) root right)
        (R259RootCrossing name key world error value protocol nameEq keyEq (cursorTrace (rootCursor packet))
          (beforeActionOccurrence (actualOccurrence (rootSite packet))) (locatedTransition (actualOccurrence (rootSite packet))) right rest root) ->
      Either (R259StepRefusal packet) (R259StepAdvance packet)
    handlePair right rest headExact (Left refused) = Left (R259AtNeighbor right rest headExact refused)
    handlePair {last} right rest headExact (Right crossing) =
      case r259AdvanceRoot packet right rest crossing of
        (next ** native) => Right (MkR259StepAdvance last right rest headExact crossing next native)
