module DGamma.L2R112AdvanceChildSite

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112ChildSite
import DGamma.L2R112ReachedChildAt

%default total
%unbound_implicits off

||| Since the requested success was at j + 5, its actual cut was j.
||| Advance the location to S j, without any further tape search.
export
0 advanceChildSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {j : Nat} -> (hit : RootBirthAt (tape input) (j + 5)) -> (five : FiveBeforeBirth hit) ->
  (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  ChildSite (tape (advanceNative input success)) child (S j)
advanceChildSite {child} input {j} hit five success =
  replace {p = \n => ChildSite (tape (advanceNative input success)) child (S n)}
    (plusRightCancel (predecessorOrdinal five) j 5 (trans (ordinalDistance five) (rootAtSlot hit)))
    (reachedChildAt input hit five success)
