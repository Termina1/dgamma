module DGamma.CP5L3R10CrossedChildMiddleEpisode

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
import DGamma.CP5L3R10CrossedChildPrefix
import DGamma.CP5L3R10DecideEpisodeRole
import DGamma.CP5L3R10CrossedChildMiddle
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

||| The actor 1 middle deletion source is itself the whole actual closed
||| episode. This is stronger than locating a separate Begin/Unload witness.
public export
0 l3r10CrossedChildMiddleEpisode : (side : Bool) ->
  (episode : ClosedEpisode Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) 1
    (sourceCut (l3r10CrossedChildPrefix side)) (sourceCut (l3r10CrossedChildMiddle side)) **
    (transitionCount (closedInside episode) = 7,
      MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) =
        sourcePart (l3r10CrossedChildMiddle side)))
l3r10CrossedChildMiddleEpisode side = chosen side
  where
    0 observe : (side : Bool) -> Maybe (episode : ClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 1
        (sourceCut (l3r10CrossedChildPrefix side)) (sourceCut (l3r10CrossedChildMiddle side)) **
        (transitionCount (closedInside episode) = 7,
          MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) =
            sourcePart (l3r10CrossedChildMiddle side)))
    observe side = l3r10WholeCheckedEpisode
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {first = sourceCut (l3r10CrossedChildPrefix side)} {end = sourceCut (l3r10CrossedChildMiddle side)}
      {word = take 9 (drop 7 (l3r7FixtureWord side))} {tape = sourcePart (l3r10CrossedChildMiddle side)}
      1 7 (sourcePartWord (l3r10CrossedChildMiddle side))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) -> (episode : ClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 1
        (sourceCut (l3r10CrossedChildPrefix side)) (sourceCut (l3r10CrossedChildMiddle side)) **
        (transitionCount (closedInside episode) = 7,
          MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) =
            sourcePart (l3r10CrossedChildMiddle side)))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
