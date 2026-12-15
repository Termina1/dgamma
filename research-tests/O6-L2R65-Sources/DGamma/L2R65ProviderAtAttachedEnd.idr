module DGamma.L2R65ProviderAtAttachedEnd

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ActiveProviderChosen

%default total
%unbound_implicits off

||| The publishing row survives the complete new successful branch. Its
||| False value is still readable and the native resolver still selects 5.
export
0 providerAtAttachedEnd : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal born)) = Just provider,
   valueFromProvider {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} @{snd fixtureDictionaries} 5 False (registry (earlyApplicationFinal born)) = Just (),
   providerOf {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} @{snd fixtureDictionaries} False (registry (earlyApplicationFinal born)) = Just 5)
providerAtAttachedEnd {provider} episode born = (found, readBack,
  activeProviderChosen (fst fixtureDictionaries) (snd fixtureDictionaries) 5 False (earlyApplicationFinal born) provider ()
    (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True))
      afterRemove (earlyApplicationFinal born) OInsertTag (earlyApplicationChecked born))
    found (arrivalProviderActive (arrival episode)) (arrivalProviderKey (arrival episode)))
  where
    afterRemove : SystemState Nat Bool (\_ => Unit) Unit String
    afterRemove = MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 fiveEight : Not (the Nat 5 = 8)
    fiveEight Refl impossible

    0 fiveSix : Not (the Nat 5 = 6)
    fiveSix Refl impossible

    0 found : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal born)) = Just provider
    found = trans (systemLocalUpdateForeign (fst fixtureDictionaries) 5 8 fiveEight afterRemove (earlyApplicationFinal born)
      (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True))
        afterRemove (earlyApplicationFinal born) OInsertTag (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (OInsert 8 Root (publishingRoot True)) afterRemove (earlyApplicationFinal born) OInsertTag (earlyApplicationChecked born))))
      (trans (publishedProviderRetained (released episode))
        (trans (systemLocalUpdateForeign (fst fixtureDictionaries) 5 6 fiveSix (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode))
          (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) (ownerBorn (arrival episode))
            (earlyApplicationFinal (opening episode)) LBeginTag (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
              (LBegin 6) (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode)) LBeginTag
              (earlyApplicationChecked (opening episode))))) (arrivalProviderFound (arrival episode))))

    0 readBack : valueFromProvider {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} @{snd fixtureDictionaries} 5 False (registry (earlyApplicationFinal born)) = Just ()
    readBack = rewrite found in arrivalProviderKey (arrival episode)
