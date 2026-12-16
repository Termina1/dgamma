module DGamma.L2R112AdvanceMeasure

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112AdvanceNativeCount

%default total
%unbound_implicits off

||| Equal native counts and one physical advance decrement the actual
||| count-minus-request-position measure, not a supplied scheduling rank.
export
0 advanceMeasure : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {j : Nat} -> (hit : RootBirthAt (tape input) (j + 5)) -> (five : FiveBeforeBirth hit) ->
  (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  (transitionCount (tape (advanceNative input success)) `minus` (S j + 5)) =
  ((transitionCount (tape input) `minus` (j + 5)) `minus` 1)
advanceMeasure input {j} hit five success =
  trans (cong (\count => count `minus` (S j + 5)) (sym (advanceNativeCount input hit five success)))
    (trans (cong (\slot => transitionCount (tape input) `minus` slot)
      (trans (cong S (sym (plusZeroRightNeutral (j + 5)))) (plusSuccRightSucc (j + 5) 0)))
      (sym (minusMinusMinusPlus (transitionCount (tape input)) (j + 5) 1)))
