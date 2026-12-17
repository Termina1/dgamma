module DGamma.R290OriginalRolePosition

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R266EmbedOccurrence
import DGamma.R278ExactOccurrenceSplit
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R285OriginalRoleHit
import DGamma.R290MemberPosition
import DGamma.R290SplitMemberPosition

%default total
%unbound_implicits off

||| Read only the scalar source coordinate of the role's own occurrence
||| lift. The two native cases use their own split, and only the attached
||| case adds the original core width before the opening prefix.
public export
0 r290OriginalRolePosition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast, a, b : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source} ->
  {edge : Transition a b} -> (role : R279BodyOrchestrationAt block edge) ->
  locatedActionOrdinal (r285OriginalRoleHit role) = transitionCount (prefixToBlockOpening block) +
    either {c = Nat} (\inside => r290MemberPosition (Builtin.fst inside))
      (\inside => transitionCount (originalCore role) + r290MemberPosition (Builtin.fst inside)) (orchestrationOrigin role)
r290OriginalRolePosition {a} {b} {block} {edge}
    role@(MkR279BodyOrchestrationAt cut core tail _ _ _ (Left (member, _))) =
  read (r278ExactOccurrenceSplit edge core member) Refl (r290SplitMemberPosition core member)
  where
    0 read :
      (seen : (front : Transitions (blockStart block) a ** rest : Transitions b cut **
        appendTransitions front (MoreTransitions edge rest) = core)) ->
      (0 exact : r278ExactOccurrenceSplit edge core member = seen) ->
      transitionCount (DPair.fst (r278ExactOccurrenceSplit edge core member)) = r290MemberPosition member ->
      locatedActionOrdinal (r285OriginalRoleHit role) =
        transitionCount (prefixToBlockOpening block) + r290MemberPosition member
    read (front ** suffix ** split) exact counted = rewrite exact in
      trans (r236NativeAppendCount (prefixToBlockOpening block) front)
        (cong (transitionCount (prefixToBlockOpening block) +)
          (trans (sym (cong (\packet => transitionCount (DPair.fst packet)) exact)) counted))
r290OriginalRolePosition {a} {b} {block} {edge}
    role@(MkR279BodyOrchestrationAt cut core tail _ _ _ (Right (member, _))) =
  read (r278ExactOccurrenceSplit edge tail member) Refl (r290SplitMemberPosition tail member)
  where
    0 read :
      (seen : (front : Transitions cut a ** rest : Transitions b (blockEnd block) **
        appendTransitions front (MoreTransitions edge rest) = tail)) ->
      (0 exact : r278ExactOccurrenceSplit edge tail member = seen) ->
      transitionCount (DPair.fst (r278ExactOccurrenceSplit edge tail member)) = r290MemberPosition member ->
      locatedActionOrdinal (r285OriginalRoleHit role) =
        transitionCount (prefixToBlockOpening block) + (transitionCount core + r290MemberPosition member)
    read (front ** suffix ** split) exact counted = rewrite exact in
      trans (r236NativeAppendCount (prefixToBlockOpening block) (appendTransitions core front))
        (cong (transitionCount (prefixToBlockOpening block) +)
          (trans (r236NativeAppendCount core front) (cong (transitionCount core +)
            (trans (sym (cong (\packet => transitionCount (DPair.fst packet)) exact)) counted))))
