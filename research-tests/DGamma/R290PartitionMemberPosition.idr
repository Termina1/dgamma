module DGamma.R290PartitionMemberPosition

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R278PartitionOccurrence
import DGamma.R290MemberPosition

%default total
%unbound_implicits off

||| Partition the actual member structurally. Its forward position
||| remains the core position or the core width plus bundle position.
public export
0 r290PartitionMemberPosition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last, a, b : SystemState name key value world error} ->
  (core : Transitions first cut) -> (bundle : Transitions cut last) ->
  (edge : Transition a b) -> (member : OccursIn edge (appendTransitions core bundle)) ->
  r290MemberPosition member = either r290MemberPosition (\there => transitionCount core + r290MemberPosition there)
    (r278PartitionOccurrence core bundle edge member)
r290PartitionMemberPosition NoTransitions _ _ _ = Refl
r290PartitionMemberPosition (MoreTransitions _ _) _ _ OccursHere = Refl
r290PartitionMemberPosition (MoreTransitions head rest) bundle edge (OccursLater member) =
  read (r278PartitionOccurrence rest bundle edge member) Refl (r290PartitionMemberPosition rest bundle edge member)
  where
    0 read : (seen : Either (OccursIn edge rest) (OccursIn edge bundle)) ->
      (0 exact : r278PartitionOccurrence rest bundle edge member = seen) ->
      r290MemberPosition member = either r290MemberPosition (\there => transitionCount rest + r290MemberPosition there) seen ->
      r290MemberPosition (OccursLater {transition = head} member) =
        either r290MemberPosition (\there => transitionCount (MoreTransitions head rest) + r290MemberPosition there)
          (r278PartitionOccurrence (MoreTransitions head rest) bundle edge (OccursLater member))
    read (Left here) exact relative = rewrite exact in cong S relative
    read (Right there) exact relative = rewrite exact in cong S relative
