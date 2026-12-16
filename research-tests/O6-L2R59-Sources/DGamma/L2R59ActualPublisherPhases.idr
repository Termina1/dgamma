module DGamma.L2R59ActualPublisherPhases

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R26WordBirth
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R35LeafSuffix
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R59ReturnedRosterPhases

%default total
%unbound_implicits off

||| All forced phases on the actual indexed publisher route with its
||| exact checked [5,4,3] lifecycle append. Root payloads and actors are
||| fixed; the supplying stem and reached states are not hard-coded.
export
0 actualPublisherRosterPhases : {ambient : Unit} -> {source : Registry Nat Bool (\_ => Unit) Unit String} ->
  {initial, oldEnd : SystemState Nat Bool (\_ => Unit) Unit String} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    0 initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
    {ambient} {source} {roots = [(5, publishingRoot False)]} {initial} stem before oldEnd) ->
  (actual : CanonicalReleaseReturn input) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination input actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (nativeTrailOfChain
    (appendTransitions (canonicalWhole input actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life)))))) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain
    (appendTransitions (canonicalWhole input actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life)))) (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (nativeTrailOfChain (appendTransitions (canonicalWhole input actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life)))) entry
actualPublisherRosterPhases input actual firstLife secondLife life =
  returnedRosterForcedPhases input actual (publisherChildLeafRoster firstLife secondLife life)
