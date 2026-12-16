module DGamma.R292RankedFrontMember

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R290MemberPosition

%default total
%unbound_implicits off

||| Follow the actual position through the front of a literal append.
||| Unlike membership by transition value, the result retains its rank.
public export
0 r292RankedFrontMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last, before, afterState : SystemState name key value world error} ->
  {step : Transition before afterState} ->
  (front : Transitions first cut) -> (rest : Transitions cut last) ->
  (slot : Nat) -> LT slot (transitionCount front) ->
  O19PhysicalAt step slot (appendTransitions front rest) ->
  (member : OccursIn step front ** r290MemberPosition member = slot)
r292RankedFrontMember NoTransitions _ _ inside _ = void (uninhabited inside)
r292RankedFrontMember (MoreTransitions _ _) _ Z _ PhysicalHead = (OccursHere ** Refl)
r292RankedFrontMember (MoreTransitions head tail) rest (S slot) (LTESucc inside) (PhysicalTail hit) =
  case r292RankedFrontMember tail rest slot inside hit of
    (member ** rank) => (OccursLater {transition = head} member ** cong S rank)
