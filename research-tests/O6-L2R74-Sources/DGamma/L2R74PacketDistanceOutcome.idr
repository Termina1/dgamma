module DGamma.L2R74PacketDistanceOutcome

import Data.Nat

%default total
%unbound_implicits off

||| Unanchored coordinates are explicitly both zero, not a strict step.
||| Anchored coordinates lose exactly five, with positivity and strictness.
public export
data PacketDistanceOutcome : Maybe Nat -> Nat -> Nat -> Type where
  PacketUnanchored : PacketDistanceOutcome Nothing 0 0
  PacketAnchored : {anchor, older, newer : Nat} ->
    (0 oldPositive : LT 0 older) -> (0 strict : LT newer older) -> (0 width : older = newer + 5) ->
    PacketDistanceOutcome (Just anchor) older newer
