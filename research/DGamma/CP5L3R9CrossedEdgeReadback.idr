module DGamma.CP5L3R9CrossedEdgeReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureReach
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Native edge rule and exact source/target readback on the two archived
||| tapes. No states are reconstructed from the printed action word.
public export
0 l3r9CrossedEdgeReadback :
  (order : Bool) -> Nat -> Maybe (Action Nat Void (const Unit) Unit Void, RuleTag,
    SystemState Nat Void (const Unit) Unit Void, SystemState Nat Void (const Unit) Unit Void)
l3r9CrossedEdgeReadback order ordinal = locate ordinal (DPair.fst (DPair.snd (l3r7FixtureReach order)))
  where
    0 locate : {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
      Nat -> Transitions first finalState -> Maybe (Action Nat Void (const Unit) Unit Void, RuleTag,
        SystemState Nat Void (const Unit) Unit Void, SystemState Nat Void (const Unit) Unit Void)
    locate site NoTransitions = Nothing
    locate Z (MoreTransitions {first} {middle} (Fired nameEq keyEq action tag checked) _) =
      Just (action, tag, first, middle)
    locate (S site) (MoreTransitions _ rest) = locate site rest
