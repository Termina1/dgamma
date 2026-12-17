module DGamma.L2R70PublisherEndpointRow

import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54LastRoot
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66ReleaseForeignRow
import DGamma.L2R70EndpointForeign
import DGamma.L2R70LifecycleRow
import DGamma.L2R70LiveEndpointRow
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read Root5's own static/live fields after the real Begin and Finish,
||| then frame that same live False provider to the original endpoint.
export
0 publisherEndpointRow : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  LiveEndpointRow (earlyApplicationFinal born) 5 Root (publishingRoot False)
publisherEndpointRow life episode born = case lifecycleRow (fst fixtureDictionaries) (snd fixtureDictionaries)
  (LBegin 5) LBeginTag Refl (publishingRootCut 2) (pubOpened life) (freshFiber (publishingRoot False) Root)
  (fst (lastPublisherInsertion publishingOriginalRoute)) (pubBegan life) of
    (opened ** (atOpen, parent, comp, live)) => case lifecycleRow (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 5) LFinishTag Refl (pubOpened life) (pubEnd life) opened atOpen (pubFinished life) of
      (finished ** (atFinish, finishParent, finishComp, finishLive)) =>
        MkLiveEndpointRow finished (trans (endpointForeign episode born 5 apart4 apart6 apart7 apart8) atFinish)
          (trans finishParent parent) (trans finishComp comp) (trans finishLive live)
  where
    0 apart4 : Not (the Nat 5 = 4)
    apart4 Refl impossible

    0 apart6 : Not (the Nat 5 = 6)
    apart6 Refl impossible

    0 apart7 : Not (the Nat 5 = 7)
    apart7 Refl impossible

    0 apart8 : Not (the Nat 5 = 8)
    apart8 Refl impossible
