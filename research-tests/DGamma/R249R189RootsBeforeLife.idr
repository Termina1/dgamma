module DGamma.R249R189RootsBeforeLife

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Nat

%default total
%unbound_implicits off

||| On these genuine leading-root tapes, both roots precede every actual
||| lifecycle occurrence, not merely those with the corresponding owner.
public export
0 r249R189RootsBeforeLife :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> (trace : Transitions initial final) ->
  rawClosingActionAt Nat R45Key Unit String R45Value 0 trace = Just (OInsert 0 Root r45Child) ->
  rawClosingActionAt Nat R45Key Unit String R45Value 1 trace = Just (OInsert 1 Root r45Child) ->
  ((offset, actor : Nat) -> (parent : Parent Nat) -> (component : Component R45Key R45Value Unit String) ->
    rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) trace = Just (OInsert actor parent component) -> Void) ->
  {root : Nat} -> {component : Component R45Key R45Value Unit String} -> {request : Action Nat R45Key R45Value Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  (life : LocatedActionOccurrence request trace) -> isLifecycleAction request = True ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal life)
r249R189RootsBeforeLife trace first second noLate {root} {component} {request} birth life lifecycle =
  beforeLife (locatedActionOrdinal life) (locatedActionOrdinal birth)
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value trace (OInsert root Root component) birth)
    (later (locatedActionOrdinal life) (rawClosingActionAtLocated Nat R45Key Unit String R45Value trace request life))
  where
    0 later : (ordinal : Nat) -> rawClosingActionAt Nat R45Key Unit String R45Value ordinal trace = Just request -> LTE 2 ordinal
    later Z read = case trans (cong isLifecycleAction (justInjective (trans (sym first) read))) lifecycle of Refl impossible
    later (S Z) read = case trans (cong isLifecycleAction (justInjective (trans (sym second) read))) lifecycle of Refl impossible
    later (S (S more)) read = LTESucc (LTESucc LTEZero)

    0 beforeLife : (lifeOrdinal, ordinal : Nat) -> rawClosingActionAt Nat R45Key Unit String R45Value ordinal trace = Just (OInsert root Root component) ->
      LTE 2 lifeOrdinal -> LT ordinal lifeOrdinal
    beforeLife _ Z read (LTESucc after) = LTESucc LTEZero
    beforeLife _ (S Z) read after = after
    beforeLife _ (S (S farther)) read after = void (noLate farther root Root component read)
