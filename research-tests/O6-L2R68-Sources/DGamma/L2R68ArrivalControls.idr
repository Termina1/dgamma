module DGamma.L2R68ArrivalControls

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R65OwnerArrival
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Both checked controls of the actual arrival; the endpoint is exactly
||| the state in which arrival performs the new owner6 insertion.
public export
0 arrivalControls : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  Transitions start (afterOldRemove arrived)
arrivalControls arrived = MoreTransitions
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) ORetireTag (oldRetired arrived))
  (MoreTransitions
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag (oldRemoved arrived)) NoTransitions)
