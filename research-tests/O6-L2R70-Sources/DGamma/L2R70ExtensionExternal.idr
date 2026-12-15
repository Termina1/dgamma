module DGamma.L2R70ExtensionExternal

import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R42Presentations
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R65ArrivalTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner
import DGamma.L2R70ArrivalExternal
import DGamma.L2R70EpisodeEndExternal
import DGamma.L2R70PublicationExtension
import DGamma.L2R70SkipPublication
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate executing extensions, not just projected labels. Physical
||| Root4 reads classify the controls and both inserts retain full components.
export
0 extensionExternal : {l, r : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (leftLife : PublishedRootLife 5 False l) -> (rightLife : PublishedRootLife 5 False r) ->
  (left : ReleasedEpisode (pubEnd leftLife) (pubCell leftLife)) ->
  (right : ReleasedEpisode (pubEnd rightLife) (pubCell rightLife)) ->
  (leftEight : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released left)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released left))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (rightEight : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released right)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released right))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (0 leftSeen : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd leftLife)) = Just (freshFiber (publishingRoot True) Root)) ->
  (0 rightSeen : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd rightLife)) = Just (freshFiber (publishingRoot True) Root)) ->
  SameExternalOrchestration (fst fixtureDictionaries) (publicationExtension leftLife left leftEight)
    (publicationExtension rightLife right rightEight)
extensionExternal leftLife rightLife left right leftEight rightEight leftSeen rightSeen =
  skipPublication leftLife _ (reverseExternalMatching (skipPublication rightLife _ (reverseExternalMatching controlsAndEnd)))
  where
    0 controlsAndEnd : SameExternalOrchestration (fst fixtureDictionaries)
      (appendTransitions (arrivalTape (arrival left)) (appendTransitions (freshRootHistory left) (rootEightTape leftEight)))
      (appendTransitions (arrivalTape (arrival right)) (appendTransitions (freshRootHistory right) (rootEightTape rightEight)))
    controlsAndEnd = sameExternalAppendSpike (fst fixtureDictionaries)
      (arrivalExternal (arrival left) (arrival right) leftSeen rightSeen)
      (episodeEndExternal left right leftEight rightEight)
