module DGamma.R277RightCoreLabels

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R264CoreGrammarTail
import DGamma.R264ReadCoreHead
import DGamma.R277RightCoreCellLabel
import DGamma.R277RightCoreVeto

%default total
%unbound_implicits off

||| Follow the actual aligned source core in native order. Its first
||| rejected cell is kept with membership; acceptance supplies labels for
||| every native occurrence, including the checked orchestration cells.
public export
0 r277RightCoreLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) ->
  {first, last : SystemState name key value world error} -> (core : Transitions first last) ->
  ActorLifecycleCore nameEq right core -> AlignedTransitions name key world error value nameEq keyEq core ->
  ({a, b : SystemState name key value world error} -> (edge : Transition a b) -> OccursIn edge core ->
    (child : name) -> (component : Component key value world error) ->
    transitionAction edge = OInsert child (ChildOf right) component -> Not (child = left)) ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
     (OccursIn edge core, R277RightCoreVeto nameEq keyEq left right edge))
    ({a, b : SystemState name key value world error} -> (edge : Transition a b) -> OccursIn edge core ->
      O19ExpandedRightLabel left right (transitionAction edge) (transitionTag edge))
r277RightCoreLabels nameEq keyEq left right NoTransitions grammar aligned birth =
  Right (\edge, there => case there of _ impossible)
r277RightCoreLabels nameEq keyEq left right (MoreTransitions head rest) grammar aligned birth =
  case r277RightCoreCellLabel nameEq keyEq left right (r264ReadCoreHead nameEq keyEq right aligned grammar)
    (birth head OccursHere) of
      Left veto => Left (_ ** _ ** head ** (OccursHere, veto))
      Right label => case r277RightCoreLabels nameEq keyEq left right rest (r264CoreGrammarTail grammar)
        (snd (alignedAppendSplit (MoreTransitions head NoTransitions) rest aligned))
        (\edge, there => birth edge (OccursLater there)) of
          Left (a ** b ** edge ** (there, veto)) => Left (a ** b ** edge ** (OccursLater there, veto))
          Right inspect => Right (prepend label inspect)
  where
    0 prepend : O19ExpandedRightLabel left right (transitionAction head) (transitionTag head) ->
      ({a, b : SystemState name key value world error} -> (edge : Transition a b) -> OccursIn edge rest ->
        O19ExpandedRightLabel left right (transitionAction edge) (transitionTag edge)) ->
      {a, b : SystemState name key value world error} -> (edge : Transition a b) -> OccursIn edge (MoreTransitions head rest) ->
      O19ExpandedRightLabel left right (transitionAction edge) (transitionTag edge)
    prepend first inspect _ OccursHere = first
    prepend first inspect edge (OccursLater there) = inspect edge there
