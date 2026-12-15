module DGamma.L2R65ArrivalTape

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival

%default total
%unbound_implicits off

||| Native controls of the old root and the new owner6 birth, spliced
||| after the publisher. There is no actor-6 lifecycle step in this segment.
public export
0 arrivalTape : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  Transitions start (ownerBorn arrived)
arrivalTape arrived = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (ORetire 4) ORetireTag (oldRetired arrived))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag (oldRemoved arrived))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 6 Root yieldingOwner) OInsertTag (ownerInserted arrived)) NoTransitions))
