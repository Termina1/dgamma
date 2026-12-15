module DGamma.L2R65OwnerArrival

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R65YieldingOwner

%default total
%unbound_implicits off

||| Prefix of the new owner's registration path. Every intermediate cut
||| is tied to its own checked action; the exact published False payload
||| is retained at the reached owner birth.
public export
record OwnerArrival (start : SystemState Nat Bool (\_ => Unit) Unit String)
  (provider : Fiber Nat Bool (\_ => Unit) Unit String) where
  constructor MkOwnerArrival
  afterOldRetire : SystemState Nat Bool (\_ => Unit) Unit String
  afterOldRemove : SystemState Nat Bool (\_ => Unit) Unit String
  ownerBorn : SystemState Nat Bool (\_ => Unit) Unit String
  0 oldRetired : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORetire 4) start = Just (ORetireTag, afterOldRetire)
  0 oldRemoved : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORemove 4) afterOldRetire = Just (ORemoveTag, afterOldRemove)
  0 ownerInserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 6 Root yieldingOwner) afterOldRemove = Just (OInsertTag, ownerBorn)
  0 freshOwnerFound : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (registry ownerBorn) = Just (freshFiber yieldingOwner Root)
  0 arrivalProviderFound : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry ownerBorn) = Just provider
  0 arrivalProviderActive : isActive (fiberLifecycle provider) = True
  0 arrivalProviderKey : lookupBinding @{snd fixtureDictionaries} False (ownedValues (fiberTable provider)) = Just ()
