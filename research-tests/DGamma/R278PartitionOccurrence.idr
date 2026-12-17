module DGamma.R278PartitionOccurrence

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Partition the given occurrence at the actual append, never by label.
public export
0 r278PartitionOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last, before, afterState : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (later : Transitions cut last) ->
  (edge : Transition before afterState) -> OccursIn edge (appendTransitions prior later) ->
  Either (OccursIn edge prior) (OccursIn edge later)
r278PartitionOccurrence NoTransitions later edge member = Right member
r278PartitionOccurrence (MoreTransitions _ rest) later edge OccursHere = Left OccursHere
r278PartitionOccurrence (MoreTransitions _ rest) later edge (OccursLater member) =
  case r278PartitionOccurrence rest later edge member of
    Left inside => Left (OccursLater inside)
    Right outside => Right outside
