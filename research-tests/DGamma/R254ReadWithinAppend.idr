module DGamma.R254ReadWithinAppend

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| A bounded physical read in the left operand is unchanged by appending
||| its actual dependent continuation.
public export
0 r254ReadWithinAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (body : Transitions first middle) -> (tail : Transitions middle last) ->
  (position : Nat) -> LT position (transitionCount body) ->
  rawClosingActionAt name key world error value position (appendTransitions body tail) =
  rawClosingActionAt name key world error value position body
r254ReadWithinAppend NoTransitions tail position bound = void (uninhabited bound)
r254ReadWithinAppend (MoreTransitions (Fired nameEq keyEq action tag checked) rest) tail Z bound = Refl
r254ReadWithinAppend (MoreTransitions step rest) tail (S position) (LTESucc bound) =
  r254ReadWithinAppend rest tail position bound
