module DGamma.L2R65ArrivalQuiet

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ArrivalTape

%default total
%unbound_implicits off

||| The actual prefix from publication to owner birth supplies the
||| required no-earlier-owner-lifecycle field, not a caller assumption.
export
0 arrivalQuiet : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  NoLifecycleBy 6 (arrivalTape arrived)
arrivalQuiet arrived = NoLifecycleByStep
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) ORetireTag (oldRetired arrived)) _ reject
  (NoLifecycleByStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag (oldRemoved arrived)) _ reject
    (NoLifecycleByStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 6 Root yieldingOwner) OInsertTag
      (ownerInserted arrived)) NoTransitions reject NoLifecycleByEnd))
  where
    0 reject : {n : Nat} -> False = True -> Not (n = 6)
    reject Refl impossible
