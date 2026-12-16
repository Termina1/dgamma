module DGamma.CP5L3R7LocateObservedAction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Produce a real native occurrence, its prefix and suffix, and the same
||| ordinal from the physical action observer. This is not a trace cast.
export
0 l3r7LocateObservedAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (tape : Transitions first end) -> (site : Nat) -> (action : Action name key value world error) ->
  (0 readback : rawClosingActionAt name key world error value site tape = Just action) ->
  (birth : LocatedActionOccurrence action tape ** locatedActionOrdinal birth = site)
l3r7LocateObservedAction NoTransitions site action readback = case readback of Refl impossible
l3r7LocateObservedAction (MoreTransitions {first} {middle} (Fired nameEq keyEq raw tag checked) tail) Z action readback =
  (MkLocatedActionOccurrence first middle NoTransitions (Fired nameEq keyEq raw tag checked) tail
    (justInjective readback) Refl ** Refl)
l3r7LocateObservedAction (MoreTransitions edge tail) (S site) action readback =
  case l3r7LocateObservedAction tail site action readback of
    (MkLocatedActionOccurrence before afterState earlier found suffix exact split ** ordinal) =>
      (MkLocatedActionOccurrence before afterState (MoreTransitions edge earlier) found suffix exact
        (cong (MoreTransitions edge) split) ** cong S ordinal)
