module DGamma.R254RootFourForeignSegment

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R254NativeWordMember
import Data.List.Elem

%default total
%unbound_implicits off

||| The authentic two-edge Root2 lifecycle segment has no Root4 owner.
||| Membership is first taken in the actual trace, not a detached path.
public export
0 r254RootFourForeignSegment :
  {first, last, before, afterState : SystemState Nat R45Key R45Value Unit String} ->
  (trace : Transitions first last) -> o19ActionWord trace = [LBegin 2, LAdvance 2] ->
  (step : Transition before afterState) -> OccursIn step trace -> Not (4 = actionOwner (transitionAction step))
r254RootFourForeignSegment trace word step hit =
  foreignLabel (replace {p = Elem (transitionAction step)} word (r254NativeWordMember trace step hit))
  where
    0 foreignLabel : {label : Action Nat R45Key R45Value Unit String} -> Elem label [LBegin 2, LAdvance 2] ->
      Not (4 = actionOwner label)
    foreignLabel Here Refl impossible
    foreignLabel (There Here) Refl impossible
    foreignLabel (There (There later)) same = void (uninhabited later)
