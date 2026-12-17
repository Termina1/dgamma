module DGamma.R248ToyControlRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R240SealedHead
import DGamma.R247ControlPhase
import Decidable.Equality

%default total
%unbound_implicits off

||| Native child or root control with its physical slot, public tag read,
||| authentic row, and exact retire/remove phase at that row.
public export
0 R248ToyControlRead :
  {initial, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (tape : Transitions initial end) -> (position : Nat) -> (selected : Nat) ->
  {action : Action Nat ToyKey ToyValue ToyRuntime String} -> O19LocalControl selected action -> RuleTag -> Type
R248ToyControlRead tape position selected control tag =
  (hit : LocatedActionOccurrence action tape **
    row : Fiber Nat ToyKey ToyValue ToyRuntime String **
    (locatedActionOrdinal hit = position, transitionTag (locatedTransition hit) = tag,
     r240TagAt position tape = Just tag,
     lookupFiber @{the (DecEq Nat) %search} selected (registry (actionBeforeState hit)) = Just row,
     R247ControlPhase (the (DecEq Nat) %search) control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit)) row))
