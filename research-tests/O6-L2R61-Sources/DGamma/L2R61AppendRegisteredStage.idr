module DGamma.L2R61AppendRegisteredStage

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Lift an independently produced native Parent0 stage along an actual
||| prefix extension, preserving its owned, observed yield equation.
export
0 appendRegisteredStage : {0 first, cut, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions first cut) -> (future : Transitions cut last) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 past) ->
  (readback : (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
    (out : Maybe (IteratorStageOutcome Nat Bool (\_ => Unit) Unit String) ** iteratorStageOutcome stage origin = out)) ->
  (lifted : IteratorStage Nat Bool Unit String (\_ => Unit) 0 (appendTransitions past future) **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome lifted origin = DPair.fst (readback origin))
appendRegisteredStage past future stage readback =
  (embedIteratorStageOccurrence (liftIn past future) stage ** keep stage readback)
  where
    0 liftIn : {0 a, b, d, src, dst : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (left : Transitions a b) -> (right : Transitions b d) -> (edge : Transition src dst) ->
      OccursIn edge left -> OccursIn edge (appendTransitions left right)
    liftIn NoTransitions _ _ missing = void (noOccurrenceInEmpty missing)
    liftIn (MoreTransitions _ _) _ _ OccursHere = OccursHere
    liftIn (MoreTransitions _ tail) right edge (OccursLater later) = OccursLater (liftIn tail right edge later)

    0 keep : (original : IteratorStage Nat Bool Unit String (\_ => Unit) 0 past) ->
      (see : (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
        (out : Maybe (IteratorStageOutcome Nat Bool (\_ => Unit) Unit String) ** iteratorStageOutcome original origin = out)) ->
      (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
      iteratorStageOutcome (embedIteratorStageOccurrence (liftIn past future) original) origin = DPair.fst (see origin)
    keep (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) see origin = DPair.snd (see origin)
