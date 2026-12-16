module DGamma.L2R112OnlyNextRequest

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R104NextPhysicalOrdinal
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112ChildSite
import DGamma.L2R112ReachedChildAt

%default total
%unbound_implicits off

||| On the exact R111 successor, every later certified success must query
||| the immediate next ordinal. This does not assert a later success.
export
0 onlyNextRequest : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {slot, next : Nat} -> (hit : RootBirthAt (tape input) slot) -> (five : FiveBeforeBirth hit) ->
  (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  {0 later : RootBirthAt (tape (advanceNative input success)) next} -> {0 laterFive : FiveBeforeBirth later} ->
  RequestedPayloadSuccess ne ke initialName initialKey owner child later laterFive (availability (advanceNative input success)) ->
  next = S slot
onlyNextRequest input hit five success further = atSite (reachedChildAt input hit five success)
  where
    0 atSite : ChildSite (tape (advanceNative input success)) child (S (predecessorOrdinal five)) -> next = S slot
    atSite (AtChildBirth parent payload site atOrdinal) =
      trans (necessaryAtAnyChildBirth further parent payload site)
        (trans (cong (+ 5) atOrdinal)
          (trans (plusSuccRightSucc (predecessorOrdinal five) 5) (sym (nextPhysicalOrdinal hit five))))
