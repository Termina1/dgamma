module DGamma.L2R61PlaceBothAtNativeRoster

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R53Publisher
import DGamma.L2R61FirstLifeCutAtZero
import DGamma.L2R61SecondLifeCutAtTwo
import DGamma.L2R61PlacePublisherAtReachedLife
import DGamma.L2R61PublisherPlacements

%default total
%unbound_implicits off

||| Join both native birth packets with the actual suffix's reached cells.
||| Abstract the base so this join does not recompute the normalization.
export
0 placeBothAtNativeRoster : {first, cut, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions first cut) -> (0 pastCount : transitionCount past = 14) ->
  (run : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4,3] cut last) ->
  (four : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True))
     (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) run))) ->
  (five : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False))
     (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) run))) ->
  (0 firstEarliest : EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) run)) 4 (publishingRoot True) four) ->
  (0 secondEarliest : EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) run)) 5 (publishingRoot False) five) ->
  (0 fourFresh : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 4 (registry (actionBeforeState four)) = Nothing) ->
  (0 fiveFresh : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 5 (registry (actionBeforeState five)) = Nothing) ->
  (0 fourAt : locatedActionOrdinal four = 12) -> (0 fiveAt : locatedActionOrdinal five = 13) ->
  PublisherPlacements (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) run))
placeBothAtNativeRoster past pastCount run four five firstEarliest secondEarliest fourFresh fiveFresh fourAt fiveAt =
  case secondLifeCutAtTwo (fst fixtureDictionaries) (snd fixtureDictionaries) run of
    (cutFour ** fourCount) => case firstLifeCutAtZero (fst fixtureDictionaries) (snd fixtureDictionaries) run of
      (cutFive ** fiveCount) => MkPublisherPlacements
        (placePublisherAtReachedLife past cutFour four firstEarliest fourFresh fourAt pastCount fourCount (lteAddRight 13))
        (placePublisherAtReachedLife past cutFive five secondEarliest fiveFresh fiveAt pastCount fiveCount (lteAddRight 14))
