module DGamma.L2R65EpisodeAfterArrival

import Data.DPair
import Data.List
import Data.List.Elem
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
import DGamma.L2R65TryChildBirth
import DGamma.L2R65FinishOwner
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleaseFreshChild
import DGamma.L2R65ReleasedEpisode

%default total
%unbound_implicits off

||| All successful steps from owner arrival to Child7 Remove compose on
||| one tape. Failure is possible at the real Child7 admission guard;
||| tryChildBirth separately retains the two precise refusals.
export
0 episodeAfterArrival : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  Maybe (ReleasedEpisode start provider)
episodeAfterArrival {start} {provider} arrived = case openOwner arrived of
  (opened ** actual) => tryAt opened actual
  where
    0 distinct : Not (the Nat 5 = 6)
    distinct Refl impossible

    0 tryAt : (opened : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ownerBorn arrived) (LBegin 6) LBeginTag) ->
      (0 actual : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal opened)) = Just
          (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
      Maybe (ReleasedEpisode start provider)
    tryAt opened actual = case tryChildBirth (earlyApplicationFinal opened) actual
      (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6)
        (ownerBorn arrived) (earlyApplicationFinal opened) LBeginTag (earlyApplicationChecked opened)) of
        Left _ => Nothing
        Right born => close born (finishOwner born actual provider providerStillHere (arrivalProviderActive arrived) (arrivalProviderKey arrived))
      where
        0 providerStillHere : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal opened)) = Just provider
        providerStillHere = trans (systemLocalUpdateForeign (fst fixtureDictionaries) 5 6 distinct
          (ownerBorn arrived) (earlyApplicationFinal opened) (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
            (LBegin 6) (ownerBorn arrived) (earlyApplicationFinal opened) LBeginTag
            (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) (ownerBorn arrived)
              (earlyApplicationFinal opened) LBeginTag (earlyApplicationChecked opened)))) (arrivalProviderFound arrived)

        0 close : (born : ChildBirth (earlyApplicationFinal opened)) -> (finished : OwnerFinished born) ->
          Maybe (ReleasedEpisode start provider)
        close born finished = Just (MkReleasedEpisode arrived opened born finished (releaseFreshChild finished))
