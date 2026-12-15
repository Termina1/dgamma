module DGamma.L2R70PublicationExtension

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R54PublicationTape
import DGamma.L2R65ArrivalTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner

%default total
%unbound_implicits off

||| Shared trace syntax, not shared states or checks. Both branches
||| supply their own publication, reached episode and final native Insert.
public export
0 publicationExtension : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) -> Transitions start (earlyApplicationFinal born)
publicationExtension life episode born = appendTransitions (rootFivePublicationTape life)
  (appendTransitions (arrivalTape (arrival episode)) (appendTransitions (freshRootHistory episode) (rootEightTape born)))
