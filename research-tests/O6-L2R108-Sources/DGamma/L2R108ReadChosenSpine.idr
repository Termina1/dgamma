module DGamma.L2R108ReadChosenSpine

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenCell
import DGamma.L2R108ChosenCellRefusal
import DGamma.L2R108ReadChosenCell
import DGamma.L2R108ChosenSpine
import DGamma.L2R108ChosenSpineRefusal

%default total
%unbound_implicits off

||| Walk the tape with its own availability. Check each cell before recursing.
export
readChosenSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (owner, child : name) -> (slots : List PacketSlot) -> (tape : Transitions a z) ->
  DGamma.CP3.AvailabilityTrace name key world error value tape ->
  Either (ChosenSpineRefusal owner child slots tape) (ChosenSpine owner child slots tape)
readChosenSpine owner child [] NoTransitions (DGamma.CP3.AvailabilityEnd state) = Right (ChosenEnd state)
readChosenSpine owner child [] (MoreTransitions edge rest) (DGamma.CP3.AvailabilityStep _ _ _ _) = Left (TooLong edge)
readChosenSpine owner child (slot :: slots) NoTransitions (DGamma.CP3.AvailabilityEnd _) = Left (TooShort slot)
readChosenSpine owner child (slot :: slots) (MoreTransitions edge rest) (DGamma.CP3.AvailabilityStep state _ _ trail) =
  case readChosenCell owner child slot edge of
    Left refusal => Left (AtFirst slot edge refusal)
    Right passed => case readChosenSpine owner child slots rest trail of
      Left refusal => Left (AfterPassed passed refusal)
      Right reached => Right (ChosenNext state edge passed reached)
