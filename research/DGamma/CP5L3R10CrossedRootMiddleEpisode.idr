module DGamma.CP5L3R10CrossedRootMiddleEpisode

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationFilter
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R10CheckedSegmentPair
import DGamma.CP5L3R10CheckSegmentPair
import DGamma.CP5L3R10CheckSegmentMask
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10ScanCheckedPrefix
import DGamma.CP5L3R10SegmentMask
import DGamma.CP5L3R10CrossedRootPrefix
import DGamma.CP5L3R10DecideEpisodeRole
import DGamma.CP5L3R10CrossedRootMiddle
import DGamma.CP5L3R10CloseCheckedTail
import DGamma.CP5L3R10InstalledWord
import DGamma.CP5L3R10WholeCheckedEpisode
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The root deletion middle begins and ends in the actual intermediate
||| tape. The whole source segment is the native root closed episode.
public export
0 l3r10CrossedRootMiddleEpisode : (side : Bool) ->
  (episode : ClosedEpisode Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) 0
    (sourceCut (l3r10CrossedRootPrefix side)) (sourceCut (l3r10CrossedRootMiddle side)) **
    (transitionCount (closedInside episode) = 9,
      MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) =
        sourcePart (l3r10CrossedRootMiddle side)))
l3r10CrossedRootMiddleEpisode side = chosen side
  where
    0 observe : (side : Bool) -> Maybe (episode : ClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 0
        (sourceCut (l3r10CrossedRootPrefix side)) (sourceCut (l3r10CrossedRootMiddle side)) **
        (transitionCount (closedInside episode) = 9,
          MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) =
            sourcePart (l3r10CrossedRootMiddle side)))
    observe side = l3r10WholeCheckedEpisode
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {first = sourceCut (l3r10CrossedRootPrefix side)} {end = sourceCut (l3r10CrossedRootMiddle side)}
      {word = take 11 (drop 1 (l3r9CrossedReplayWord False side))} {tape = sourcePart (l3r10CrossedRootMiddle side)}
      0 9 (sourcePartWord (l3r10CrossedRootMiddle side))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) -> (episode : ClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 0
        (sourceCut (l3r10CrossedRootPrefix side)) (sourceCut (l3r10CrossedRootMiddle side)) **
        (transitionCount (closedInside episode) = 9,
          MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) =
            sourcePart (l3r10CrossedRootMiddle side)))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
