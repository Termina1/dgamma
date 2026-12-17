module DGamma.L2R72RestoredPassage

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape

%default total
%unbound_implicits off

||| Whole restoration of the restricted packet route. Both state families
||| and the passage are the native runs produced by the replay; the square
||| and equality to the actual original tape are erased evidence.
public export
record RestoredPassage {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
  (run : Transitions first last) (root : Nat) (comp : Component Bool (\_ => Unit) Unit String)
  (newFinal : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkRestoredPassage
  oldFamily : Nat -> SystemState Nat Bool (\_ => Unit) Unit String
  newFamily : Nat -> SystemState Nat Bool (\_ => Unit) Unit String
  reachedPassage : PacketPassage oldFamily newFamily first last newFinal
  0 originalTapeExact : oldPacketTape oldFamily newFamily reachedPassage = run
  0 movedRootExact : passageRoot reachedPassage = root
  0 movedComponentExact : passageComponent reachedPassage = comp
  0 restoredSquare : PacketWholeEndpointTransport oldFamily newFamily reachedPassage
