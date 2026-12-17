module DGamma.R290SplitMemberPosition

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R278ExactOccurrenceSplit
import DGamma.R290MemberPosition

%default total
%unbound_implicits off

||| The prefix of the actual split at a given member counts its forward
||| position. No equality is asserted between splits or their witnesses.
public export
0 r290SplitMemberPosition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, a, b : SystemState name key value world error} -> {edge : Transition a b} ->
  (body : Transitions first last) -> (member : OccursIn edge body) ->
  transitionCount (DPair.fst (r278ExactOccurrenceSplit edge body member)) = r290MemberPosition member
r290SplitMemberPosition (MoreTransitions _ _) OccursHere = Refl
r290SplitMemberPosition {last} {a} {b} {edge} (MoreTransitions {middle} head rest) (OccursLater member) =
  read (r278ExactOccurrenceSplit edge rest member) Refl (r290SplitMemberPosition rest member)
  where
    0 read :
      (seen : (front : Transitions middle a ** suffix : Transitions b last ** appendTransitions front (MoreTransitions edge suffix) = rest)) ->
      (0 exact : r278ExactOccurrenceSplit edge rest member = seen) ->
      transitionCount (DPair.fst (r278ExactOccurrenceSplit edge rest member)) = r290MemberPosition member ->
      transitionCount (DPair.fst (r278ExactOccurrenceSplit edge (MoreTransitions head rest) (OccursLater member))) =
        r290MemberPosition (OccursLater {transition = head} member)
    read (front ** suffix ** split) exact counted = rewrite exact in
      cong S (trans (sym (cong (\packet => transitionCount (DPair.fst packet)) exact)) counted)
