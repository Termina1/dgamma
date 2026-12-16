module DGamma.L2R106NormalizeRestricted

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R106UnslottedInput
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106IterateFromRawFive
import DGamma.L2R106NoLiteralSuccess
import DGamma.L2R106ExcludeAtReached
import DGamma.L2R106SlotFreeObservations
import DGamma.L2R106ReachedChecks
import DGamma.L2R106RunReachedChecks
import DGamma.L2R106RestrictedNormalization

%default total
%unbound_implicits off

||| No caller-supplied slot. The only execution is the returned restricted
||| itinerary; the endpoint laws consume that same value at quantity zero.
export
normalizeRestricted : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) ->
  (reached : UnslottedInput initialName initialKey initial **
    (successes : Nat ** RestrictedNormalization ne ke source reached successes))
normalizeRestricted ne ke source = case iterateFromRawFive ne ke source of
  (reached ** (successes ** itinerary)) =>
    (reached ** (successes ** MkRestrictedNormalization itinerary
      (\observe => fst (slotFreeObservations observe itinerary))
      (fst (snd (slotFreeObservations ne itinerary))) (snd (snd (slotFreeObservations ne itinerary)))
      (tapeUnique reached) (runReachedChecks itinerary) (excludeAtReached itinerary)))
