module DGamma.L2R58LocatedPublishersAfterChild

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R48BoundWindows

%default total
%unbound_implicits off

||| Both publishers are located on one checked tape. They share the
||| dependent cut between Root5's body and Root4's opening. The caller
||| instantiates all four tapes, without an equality between executions.
public export
record LocatedPublishersAfterChild
  {0 initial, opensFive, handover, closesFour, final : SystemState Nat Bool (\_ => Unit) Unit String}
  (0 whole : Transitions initial final)
  (0 beforeFive : Transitions initial opensFive)
  (0 handoverCut : Transitions initial handover)
  (0 throughFour : Transitions initial closesFour) where
  constructor MkLocatedPublishersAfterChild
  0 locatedFive : WindowAtNativeCuts 5 whole beforeFive handoverCut
  0 locatedFour : WindowAtNativeCuts 4 whole handoverCut throughFour
  0 locatedFiveBeforeFour : BlockBefore Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) whole
    5 4 (placedWindow locatedFive) (placedWindow locatedFour)
