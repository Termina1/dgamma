module DGamma.L2R103ReadNativeEdgeAt

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103NativeEdgeAt

%default total
%unbound_implicits off

||| Descend through the input once to the queried ordinal. Extend the
||| occurrence and its matching production prefix together on return.
export
readNativeEdgeAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  (run : Transitions first last) ->
  DGamma.CP3.AvailabilityTrace name key world error value run -> (slot : Nat) ->
  Either (LTE (transitionCount run) slot) (NativeEdgeAt run slot)
readNativeEdgeAt NoTransitions (DGamma.CP3.AvailabilityEnd _) slot = Left LTEZero
readNativeEdgeAt {name} {key} {world} {error} {value}
    (MoreTransitions edge rest) (DGamma.CP3.AvailabilityStep source _ _ later) Z =
  Right (atHead source edge rest later)
  where
    atHead : {0 middle, final : SystemState name key value world error} ->
      (before : SystemState name key value world error) -> (step : Transition before middle) ->
      (suffix : Transitions middle final) ->
      DGamma.CP3.AvailabilityTrace name key world error value suffix ->
      NativeEdgeAt (MoreTransitions step suffix) 0
    atHead before step NoTransitions (DGamma.CP3.AvailabilityEnd target) =
      MkNativeEdgeAt (transitionAction step)
        (MkLocatedActionOccurrence before target NoTransitions step NoTransitions Refl Refl)
        (DGamma.CP3.AvailabilityEnd before) Refl
    atHead before step (MoreTransitions next tail) (DGamma.CP3.AvailabilityStep target _ _ _) =
      MkNativeEdgeAt (transitionAction step)
        (MkLocatedActionOccurrence before target NoTransitions step (MoreTransitions next tail) Refl Refl)
        (DGamma.CP3.AvailabilityEnd before) Refl
readNativeEdgeAt (MoreTransitions _ rest) (DGamma.CP3.AvailabilityStep source edge _ later) (S slot) =
  case readNativeEdgeAt rest later slot of
    Left beyond => Left (LTESucc beyond)
    Right (MkNativeEdgeAt label (MkLocatedActionOccurrence before after front step suffix seen split) preTrail exact) =>
      Right (MkNativeEdgeAt label
        (MkLocatedActionOccurrence before after (MoreTransitions edge front) step suffix seen
          (cong (MoreTransitions edge) split))
        (DGamma.CP3.AvailabilityStep source edge front preTrail) (cong S exact))
