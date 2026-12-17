module DGamma.L2R106IterateFromRawFive

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105IterateByCount
import DGamma.L2R105RestrictedIteration
import DGamma.L2R106DiscoverRawFive
import DGamma.L2R106FiveTapeSearch
import DGamma.L2R106NoRawFive
import DGamma.L2R106FoundFive
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot
import DGamma.L2R106SlotFreeIteration

%default total
%unbound_implicits off

||| Search only the original tape. On a hit, call R105 once at j + 5;
||| the R105 itinerary itself records every subsequent actual trial.
export
iterateFromRawFive : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) ->
  (reached : UnslottedInput initialName initialKey initial **
    (successes : Nat ** SlotFreeIteration ne ke source reached successes))
iterateFromRawFive ne ke source = case discoverRawFive (checkedTape source) of
  TapeLacksFive absent => (source ** (0 ** InitialFiveAbsent absent))
  TapeHasFive j anchor => case iterateByCount ne ke (requestAt source (j + 5)) of
    (terminal ** (successes ** itinerary)) =>
      (withoutSlot terminal ** (successes ** IteratedFromFive j anchor terminal itinerary))
