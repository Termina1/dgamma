module DGamma.L2R106ExcludeAtReached

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105TrialSuccess
import DGamma.L2R106NoRawFive
import DGamma.L2R106NoFiveNoSuccess
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106NoLiteralSuccess
import DGamma.L2R106ExcludeAfterTrial

%default total
%unbound_implicits off

||| Covers all three cases: no initial raw Five, a real initial refusal,
||| and a real refusal after one or more successful moves.
export
0 excludeAtReached : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  SlotFreeIteration ne ke source reached successes -> NoLiteralSuccess ne ke reached
excludeAtReached (InitialFiveAbsent absent) = \_, candidate, _ => noFiveNoSuccess absent candidate
excludeAtReached {source} (IteratedFromFive j anchor terminal itinerary) = excludeAfterTrial source j anchor itinerary
