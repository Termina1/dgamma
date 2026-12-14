module DGamma.L2R61PublisherPlacements

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R61PublisherCutPlacement

%default total
%unbound_implicits off

||| Both selected indexed publisher placements on one tape, kept separate
||| from the universal production placement theorem.
public export
record PublisherPlacements {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
  (trace : Transitions first last) where
  constructor MkPublisherPlacements
  placedFour : PublisherCutPlacement trace 4 True 12 16
  placedFive : PublisherCutPlacement trace 5 False 13 14
