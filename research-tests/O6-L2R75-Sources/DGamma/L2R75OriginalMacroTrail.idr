module DGamma.L2R75OriginalMacroTrail

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail

%default total
%unbound_implicits off

||| This is the R74 original phase trail transported through R72's
||| literal tape equality. It is not a scanner witness on an equal word.
public export
originalMacroTrail :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run
originalMacroTrail actual = replace
  {p = \tape => DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape}
  (originalTapeExact actual) (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
