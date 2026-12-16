module DGamma.L2R101ObserveChildCuts

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R101AdvanceChildLookup
import DGamma.L2R101CheckedWord
import DGamma.L2R101ChildFrameStep
import DGamma.L2R101ChildLookup
import DGamma.L2R101ChildMark
import DGamma.L2R101ChildWordPlan
import DGamma.L2R101ObservedChildCut

%default total
%unbound_implicits off

||| One structural traversal of immutable Fired cells. A successor lookup
||| is used only at the next actual cell. The tail consumer sees its own
||| real entrance prefix, not an independently furnished source.
export
0 observeChildCuts : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (seed, child : Component Bool (\_ => Unit) Unit String) -> (0 empty : EmptyChildPayload child) ->
  {0 start, a, z, end : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  (past : Transitions start a) -> (later : Transitions z end) ->
  {0 reqs : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)} -> {0 mark : ChildMark} ->
  (0 planned : ChildWordPlan child mark reqs) -> (0 word : CheckedWord tape reqs) ->
  (0 seen : ChildLookup ne child mark a) ->
  (0 continue : (atTail : Transitions start z) -> NativeCutFacts (ObservedChildCut ne ke seed child) atTail later) ->
  NativeCutFacts (ObservedChildCut ne ke seed child) past (appendTransitions tape later)
observeChildCuts ne ke seed child empty past later FrameEnd WordEnd seen continue = continue past
observeChildCuts ne ke seed child empty {a} past later (FrameThen step steps)
    (WordStep {b} dn dk op tag checked rest) seen continue =
  case advanceChildLookup dn ne dk ke seed child empty a b step seen checked of
    (childAtNext, quiet, control) => NativeCutStep (quiet, control)
      (observeChildCuts ne ke seed child empty
        (appendTransitions past (MoreTransitions (Fired {before = a} {afterState = b} dn dk op tag checked) NoTransitions))
        later steps rest childAtNext continue)
