module DGamma.R250LocateRuleAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R250RuleReadAt
import Data.Maybe

%default total
%unbound_implicits off

||| Positive action/tag readback gives an actual native occurrence, its
||| coordinate and its real tag. No action map is supplied to the locator.
public export
0 r250LocateRuleAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  (ordinal : Nat) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  r250RuleReadAt ordinal tape = Just (action, tag) ->
  (hit : LocatedActionOccurrence action tape **
    (locatedActionOrdinal hit = ordinal, transitionTag (locatedTransition hit) = tag))
r250LocateRuleAt NoTransitions ordinal action tag read = case read of Refl impossible
r250LocateRuleAt (MoreTransitions (Fired ne ke request firedTag checked) rest) Z action tag read =
  (MkLocatedActionOccurrence _ _ NoTransitions (Fired ne ke request firedTag checked) rest
    (cong fst (justInjective read)) Refl ** (Refl, cong snd (justInjective read)))
r250LocateRuleAt (MoreTransitions edge rest) (S ordinal) action tag read =
  case r250LocateRuleAt rest ordinal action tag read of
    (MkLocatedActionOccurrence before afterState front native suffix exact split ** (at, tagged)) =>
      (MkLocatedActionOccurrence before afterState (MoreTransitions edge front) native suffix exact
        (cong (MoreTransitions edge) split) ** (cong S at, tagged))
