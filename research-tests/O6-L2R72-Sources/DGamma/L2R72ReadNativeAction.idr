module DGamma.L2R72ReadNativeAction

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R72NativeActionRead

%default total
%unbound_implicits off

||| Executable physical readback, synchronized with the same checked tape.
||| Past-end is distinguished from every in-range action, including a
||| non-Root or a non-Remove. No comparison of component functions is used.
export
readNativeAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run -> (slot : Nat) ->
  Either (LTE (transitionCount run) slot) (NativeActionRead run slot)
readNativeAction NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) slot = Left LTEZero
readNativeAction {name} {key} {world} {error} {value}
    (MoreTransitions edge rest) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep before _ _ trail) Z =
  Right (atHead before edge rest trail)
  where
    atHead : {0 b, c : SystemState name key value world error} ->
      (source : SystemState name key value world error) -> (step : Transition source b) ->
      (later : Transitions b c) -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value later ->
      NativeActionRead (MoreTransitions step later) 0
    atHead source step NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd target) =
      MkNativeActionRead (transitionAction step) (MkLocatedActionOccurrence source target NoTransitions step NoTransitions Refl Refl) Refl
    atHead source step (MoreTransitions next tail) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep target _ _ descendants) =
      MkNativeActionRead (transitionAction step)
        (MkLocatedActionOccurrence source target NoTransitions step (MoreTransitions next tail) Refl Refl) Refl
readNativeAction (MoreTransitions _ rest) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep before edge _ trail) (S slot) =
  case readNativeAction rest trail slot of
    Left beyond => Left (LTESucc beyond)
    Right (MkNativeActionRead label (MkLocatedActionOccurrence source target past actual later seen split) ordinal) =>
      Right (MkNativeActionRead label (MkLocatedActionOccurrence source target (MoreTransitions edge past)
        actual later seen (cong (MoreTransitions edge) split)) (cong S ordinal))
