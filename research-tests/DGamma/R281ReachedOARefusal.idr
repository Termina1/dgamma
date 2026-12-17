module DGamma.R281ReachedOARefusal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281ReachedLeftRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Branch order: reached non-contact; reached right rule or owner;
||| reached left birth or parent mismatch; exact control/activation alias.
||| No refusal means failure of every possible scheduling route.
public export
0 R281ReachedOARefusal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  (left : LocatedActionOccurrence leftRequest tape) ->
  (right : LocatedActionOccurrence rightRequest tape) -> (rightOwner : name) -> Type
R281ReachedOARefusal {name} {key} {world} {error} {value} nameEq keyEq left right rightOwner =
  Either (Not (S (locatedActionOrdinal left) = locatedActionOrdinal right))
    (Either
      (Either (PaperOrchestrationStep (locatedTransition right))
        (Either (r259ReadActivation (transitionAction (locatedTransition right)) (transitionTag (locatedTransition right)) = Nothing)
          (PaperActivationStep (locatedTransition right), Not (transitionActor (locatedTransition right) = rightOwner))))
      (Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition left))
        (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
          parent : Parent name ** (R264ControlRow nameEq keyEq parent controlled control (locatedTransition left),
            controlled = transitionActor (locatedTransition right)))))
