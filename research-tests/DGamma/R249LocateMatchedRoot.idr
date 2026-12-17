module DGamma.R249LocateMatchedRoot

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the accepted match of this genuine left root occurrence. A left
||| skip cannot consume it. A right skip prepends its actual transition;
||| neither side's ordinals are presumed to agree.
public export
0 r249LocateMatchedRoot :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {a, b, c, d : SystemState name key value world error} ->
  {left : Transitions a b} -> {right : Transitions c d} -> {action : Action name key value world error} ->
  SameExternalOrchestration nameEq left right ->
  (located : LocatedActionOccurrence action left) ->
  RootOrchestrationStep nameEq (locatedTransition located) ->
  LocatedActionOccurrence action right
r249LocateMatchedRoot SameExternalOrchestrationEnd
    (MkLocatedActionOccurrence _ _ NoTransitions _ _ _ split) root = case split of Refl impossible
r249LocateMatchedRoot SameExternalOrchestrationEnd
    (MkLocatedActionOccurrence _ _ (MoreTransitions _ _) _ _ _ split) root = case split of Refl impossible
r249LocateMatchedRoot (SkipLeftInternal _ _ excluded rest)
    (MkLocatedActionOccurrence _ _ NoTransitions _ _ _ split) root =
  case split of Refl => void (excluded root)
r249LocateMatchedRoot (SkipLeftInternal _ _ excluded rest)
    (MkLocatedActionOccurrence before afterState (MoreTransitions _ prior) edge suffix exact split) root =
  case split of Refl => r249LocateMatchedRoot rest (MkLocatedActionOccurrence before afterState prior edge suffix exact Refl) root
r249LocateMatchedRoot (SkipRightInternal edge rest excluded relation) located root =
  case r249LocateMatchedRoot relation located root of
    MkLocatedActionOccurrence before afterState prior found suffix exact split =>
      MkLocatedActionOccurrence before afterState (MoreTransitions edge prior) found suffix exact (cong (MoreTransitions edge) split)
r249LocateMatchedRoot (MatchExternalInput _ _ _ _ rhs rest rightRoot leftExact rightExact relation)
    (MkLocatedActionOccurrence _ _ NoTransitions _ _ exact split) root =
  case split of Refl => MkLocatedActionOccurrence _ _ NoTransitions rhs rest (trans rightExact (trans (sym leftExact) exact)) Refl
r249LocateMatchedRoot (MatchExternalInput _ _ _ _ rhs rest rightRoot leftExact rightExact relation)
    (MkLocatedActionOccurrence before afterState (MoreTransitions _ prior) edge suffix exact split) root =
  case split of
    Refl => case r249LocateMatchedRoot relation (MkLocatedActionOccurrence before afterState prior edge suffix exact Refl) root of
      MkLocatedActionOccurrence foundBefore foundAfter foundPrior foundEdge foundSuffix foundExact foundSplit =>
        MkLocatedActionOccurrence foundBefore foundAfter (MoreTransitions rhs foundPrior) foundEdge foundSuffix foundExact
          (cong (MoreTransitions rhs) foundSplit)
