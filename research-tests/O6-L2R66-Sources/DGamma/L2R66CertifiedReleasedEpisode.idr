module DGamma.L2R66CertifiedReleasedEpisode

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OpenOwner
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65FinishOwner
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleaseFreshChild
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterDisjoint
import DGamma.L2R66OpenedTrueDecision
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66OpeningForeignRow
import DGamma.L2R66CertifiedChildBirth

%default total
%unbound_implicits off

||| On the real arrival, certify the disjointness and name decisions at
||| the exact opening. The R65 witnessed Finish and licensed child Remove
||| consume that positive ChildBirth; no hypothetical child row is used.
export
0 certifiedReleasedEpisode : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  (0 clear : rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (afterOldRemove arrived)))) = True) ->
  (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 7 (registry start) = Nothing) -> ReleasedEpisode start provider
certifiedReleasedEpisode {start} {provider} arrived clear absent = case openOwner arrived of
  (opening ** actual) => run opening actual
  where
    0 sevenFour : Not (the Nat 7 = 4)
    sevenFour Refl impossible

    0 sevenSix : Not (the Nat 7 = 6)
    sevenSix Refl impossible

    0 fiveSix : Not (the Nat 5 = 6)
    fiveSix Refl impossible

    0 run : (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ownerBorn arrived) (LBegin 6) LBeginTag) ->
      (0 actual : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal opening)) = Just
          (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
      ReleasedEpisode start provider
    run opening actual = complete (certifiedChildBirth (earlyApplicationFinal opening) actual valid
      (openedTrueDecision arrived opening actual clear)
      (trans (openingForeignRow arrived opening 7 sevenFour sevenSix) absent))
      where
        0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (earlyApplicationFinal opening) = True
        valid = checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6)
          (ownerBorn arrived) (earlyApplicationFinal opening) LBeginTag (earlyApplicationChecked opening)

        0 providerAtOpen : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
          @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal opening)) = Just provider
        providerAtOpen = trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (LBegin 6) LBeginTag
          (ownerBorn arrived) (earlyApplicationFinal opening) fiveSix (earlyApplicationChecked opening))
          (arrivalProviderFound arrived)

        0 close : (born : ChildBirth (earlyApplicationFinal opening)) -> OwnerFinished born -> ReleasedEpisode start provider
        close born finished = MkReleasedEpisode arrived opening born finished (releaseFreshChild finished)

        0 complete : ChildBirth (earlyApplicationFinal opening) -> ReleasedEpisode start provider
        complete born = close born (finishOwner born actual provider providerAtOpen (arrivalProviderActive arrived) (arrivalProviderKey arrived))
