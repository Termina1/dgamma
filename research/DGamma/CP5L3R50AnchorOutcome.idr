module DGamma.CP5L3R50AnchorOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret one local callback result in this actor's effect frame. The
||| literal continuation is retained; the forward effect state is not moved
||| or identified with the other anchor's state.
public export
l3r50AnchorOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} -> {deps : List key} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (provision : CoeffectSpec key) ->
  (actor : name) -> (rest : List (StepEffect key value world error deps provision)) ->
  (anchor : EffectState name key value world) ->
  Maybe (Either error (LocalState key value world provision,
    LocalState key value world provision -> LocalState key value world provision)) ->
  Maybe (IteratorStageOutcome name key value world error)
l3r50AnchorOutcome nameEq keyEq provision actor rest anchor Nothing = Nothing
l3r50AnchorOutcome nameEq keyEq provision actor rest anchor (Just (Left failure)) = Just (IteratorRaised failure)
l3r50AnchorOutcome nameEq keyEq provision actor rest anchor (Just (Right (after, undo))) =
  Just (IteratorYielded
    (setEffectTable @{nameEq} actor (ownedValues (localTable after))
      (setEffectAmbient (localWorld after) anchor))
    (yieldedInverseEffectMap nameEq keyEq actor provision undo)
    (MkIteratorContinuation rest))
