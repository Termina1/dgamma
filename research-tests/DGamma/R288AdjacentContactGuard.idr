module DGamma.R288AdjacentContactGuard

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R281MeasureReachedContact

%default total
%unbound_implicits off

||| Read the actual native contact observation from the physical adjacency
||| of these exact two occurrences; retain its own joint and tape frame.
public export
0 r288AdjacentContactGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  (left : LocatedActionOccurrence leftRequest tape) ->
  (right : LocatedActionOccurrence rightRequest tape) ->
  locatedActionOrdinal right = S (locatedActionOrdinal left) ->
  (contact : (joint : actionAfterState left = actionBeforeState right **
    (S (locatedActionOrdinal left) = locatedActionOrdinal right,
     appendTransitions (beforeActionOccurrence left) (MoreTransitions (locatedTransition left)
       (MoreTransitions (replace {p = \at => Transition at (actionAfterState right)} (sym joint) (locatedTransition right))
         (afterActionOccurrence right))) = tape)) ** r281MeasureReachedContact left right = Right contact)
r288AdjacentContactGuard {tape} left right adjacent = read (r281MeasureReachedContact left right) Refl
  where
    0 Contact : Type
    Contact = (joint : actionAfterState left = actionBeforeState right **
      (S (locatedActionOrdinal left) = locatedActionOrdinal right,
       appendTransitions (beforeActionOccurrence left) (MoreTransitions (locatedTransition left)
         (MoreTransitions (replace {p = \at => Transition at (actionAfterState right)} (sym joint) (locatedTransition right))
           (afterActionOccurrence right))) = tape))

    0 read : (seen : Either (Not (S (locatedActionOrdinal left) = locatedActionOrdinal right)) Contact) ->
      (0 observed : r281MeasureReachedContact left right = seen) ->
      (contact : Contact ** r281MeasureReachedContact left right = Right contact)
    read (Left apart) _ = void (apart (sym adjacent))
    read (Right contact) observed = (contact ** observed)
