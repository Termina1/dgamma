module DGamma.L2R65OpenOwner

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ActiveProviderChosen

%default total
%unbound_implicits off

||| Genuine owner6 Begin. The committed view is determined from the
||| published False value on the actual owner-birth registry.
export
0 openOwner : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrival : OwnerArrival start provider) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ownerBorn arrival) (LBegin 6) LBeginTag **
    lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal opening)) = Just
       (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView))))
openOwner {provider} arrival = (MkCheckedEarlyApplication opened checked **
  lookupReplacedFiber @{fst fixtureDictionaries} 6 (freshFiber yieldingOwner Root) row
    (registry (ownerBorn arrival)) (freshOwnerFound arrival))
  where
    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView))

    opened : SystemState Nat Bool (\_ => Unit) Unit String
    opened = MkSystemState (worldState (ownerBorn arrival))
      (replaceBinding @{fst fixtureDictionaries} 6 row (registry (ownerBorn arrival)))

    0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ownerBorn arrival) = True
    valid = checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 6 Root yieldingOwner) (afterOldRemove arrival) (ownerBorn arrival) OInsertTag (ownerInserted arrival)

    0 chosen : providerOf {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} @{snd fixtureDictionaries} False (registry (ownerBorn arrival)) = Just 5
    chosen = activeProviderChosen (fst fixtureDictionaries) (snd fixtureDictionaries) 5 False (ownerBorn arrival)
      provider () valid (arrivalProviderFound arrival) (arrivalProviderActive arrival) (arrivalProviderKey arrival)

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 6) (ownerBorn arrival) = Just (LBeginTag, opened)
    raw = rewrite freshOwnerFound arrival in rewrite chosen in Refl

    0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 6) (ownerBorn arrival) = Just (LBeginTag, opened)
    checked = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) (ownerBorn arrival) opened LBeginTag valid raw
