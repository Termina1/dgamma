module DGamma.R281MeasureReachedContact

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264EqualWidthSuffix
import Decidable.Equality

%default total
%unbound_implicits off

||| Measure directed contact between two actual reached occurrences.
||| The positive result identifies the intermediate state and the literal
||| suffix using the full tape; matching action labels would not suffice.
public export
0 r281MeasureReachedContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  (left : LocatedActionOccurrence leftRequest tape) ->
  (right : LocatedActionOccurrence rightRequest tape) ->
  Either (Not (S (locatedActionOrdinal left) = locatedActionOrdinal right))
    (same : actionAfterState left = actionBeforeState right **
      (S (locatedActionOrdinal left) = locatedActionOrdinal right,
       appendTransitions (beforeActionOccurrence left)
         (MoreTransitions (locatedTransition left)
           (MoreTransitions (replace {p = \at => Transition at (actionAfterState right)} (sym same) (locatedTransition right))
             (afterActionOccurrence right))) = tape))
r281MeasureReachedContact {name} {key} {world} {error} {value} {tape} left right =
  case decEq (S (locatedActionOrdinal left)) (locatedActionOrdinal right) of
    No noncontact => Left noncontact
    Yes width => case r264EqualWidthSuffix
      (appendTransitions (beforeActionOccurrence left) (MoreTransitions (locatedTransition left) NoTransitions))
      (afterActionOccurrence left) (beforeActionOccurrence right) (MoreTransitions (locatedTransition right) (afterActionOccurrence right))
      (trans (appendTransitionsAssociative (beforeActionOccurrence left) (MoreTransitions (locatedTransition left) NoTransitions)
        (afterActionOccurrence left)) (trans (actionOccurrenceDecomposition left) (sym (actionOccurrenceDecomposition right))))
      (trans (oneMore (beforeActionOccurrence left) (locatedTransition left)) width) of
        exact => Right (cong fst exact ** (width, join (beforeActionOccurrence left)
          (locatedTransition left) (locatedTransition right) (afterActionOccurrence left) (afterActionOccurrence right)
          (actionOccurrenceDecomposition left) exact))
  where
    0 oneMore : {a, b, c : SystemState name key value world error} ->
      (prior : Transitions a b) -> (edge : Transition b c) ->
      transitionCount (appendTransitions prior (MoreTransitions edge NoTransitions)) = S (transitionCount prior)
    oneMore NoTransitions _ = Refl
    oneMore (MoreTransitions _ later) edge = cong S (oneMore later edge)

    0 join : {a, b, c, d : SystemState name key value world error} ->
      (earlier : Transitions first a) -> (x : Transition a b) -> (y : Transition c d) ->
      (leftRest : Transitions b final) -> (rightRest : Transitions d final) ->
      appendTransitions earlier (MoreTransitions x leftRest) = tape ->
      (exact : the (at : SystemState name key value world error ** Transitions at final) (b ** leftRest) =
        (c ** MoreTransitions y rightRest)) ->
      appendTransitions earlier (MoreTransitions x (MoreTransitions
        (replace {p = \at => Transition at d} (sym (cong fst exact)) y) rightRest)) = tape
    join earlier x y _ suffix full Refl = full
