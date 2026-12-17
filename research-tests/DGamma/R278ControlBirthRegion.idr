module DGamma.R278ControlBirthRegion

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R278PartitionOccurrence
import DGamma.R278LocatedEdgeOccurs

%default total
%unbound_implicits off

||| Partition the exact pre-control birth: before the selected right opening
||| or inside the selected right body before the control. The opening itself
||| is a checked Begin and cannot be the Insert being located.
public export
0 r278ControlBirthRegion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, controlled : name} ->
  {first, cut, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (earlier : Transitions (blockStart block) cut) ->
  (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert controlled (ChildOf owner) component) (appendTransitions (prefixToBlockOpening block) earlier)) ->
  Either (OccursIn (locatedTransition birth) (traceBeforeBlock block)) (OccursIn (locatedTransition birth) earlier)
r278ControlBirthRegion {owner} {controlled} block earlier component birth =
  case r278PartitionOccurrence (prefixToBlockOpening block) earlier (locatedTransition birth) (r278LocatedEdgeOccurs birth) of
    Right inside => Right inside
    Left beforeBody => case r278PartitionOccurrence (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) NoTransitions) (locatedTransition birth) beforeBody of
      Left exterior => Left exterior
      Right atOpening => void (contradiction
        (trans (sym (locatedAction birth)) (openingAction (locatedTransition birth) atOpening)))
  where
    0 openingAction : {before, afterState : SystemState name key value world error} ->
      (step : Transition before afterState) -> OccursIn step (MoreTransitions (beginTransition (blockOpening block)) NoTransitions) ->
      transitionAction step = LBegin owner
    openingAction _ OccursHere = Refl
    openingAction _ (OccursLater member) impossible
    0 contradiction : OInsert controlled (ChildOf owner) component = LBegin owner -> Void
    contradiction Refl impossible
