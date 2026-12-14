module DGamma.L2R61ReturnedPublisherCutPlacement

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
import DGamma.L2R53Publisher
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R35LeafSuffix
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ChildLife
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R58PublisherChildTape
import DGamma.L2R59CompleteReturnedRoster
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads
import DGamma.L2R60WholeReleasePrefixCut
import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix
import DGamma.CP4RuntimeBindings
import DGamma.L2R61PublisherCutPlacement
import DGamma.L2R61ReturnedBaseLength
import DGamma.L2R61ReturnedFirstBirth
import DGamma.L2R61ReturnedRootBirths
import DGamma.L2R61FirstLifeCutAtZero
import DGamma.L2R61SecondLifeCutAtTwo
import DGamma.L2R61PlacePublisherAtReachedLife

import DGamma.L2R61PublisherPlacements
import DGamma.L2R61PlaceBothAtNativeRoster

%default total
%unbound_implicits off

||| Both publishers witnessed in the original returned roster: each native
||| earliest birth, its fresh read, and its own ordered Begin/Finish cuts.
export
0 returnedPublisherCutPlacement : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (four : PublishedRootLife 4 True (pubEnd five)) -> (child : ChildThreeLife (pubEnd four)) ->
  PublisherPlacements (appendTransitions (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child)))
returnedPublisherCutPlacement actual five four child =
  onBase (canonicalWhole publishingReadySource actual) (returnedBaseLength actual)
    (publisherChildLeafRoster five four child) (returnedFirstBirth actual) (returnedRootBirths actual)
  where
    0 onBase : {first, mid, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (past : Transitions first mid) -> (0 pastCount : transitionCount past = 14) ->
      (roster : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4,3] mid last) ->
      (readFirst : (tail : Transitions mid last) ->
        (birth : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True)) (appendTransitions past tail) **
          (EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
            (appendTransitions past tail) 4 (publishingRoot True) birth,
           lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
             @{fst fixtureDictionaries} 4 (registry (actionBeforeState birth)) = Nothing,
           locatedActionOrdinal birth = 12))) ->
      (readBoth : (tail : Transitions mid last) ->
        (four : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True)) (appendTransitions past tail) **
         five : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False)) (appendTransitions past tail) **
          (locatedActionOrdinal four = 12, locatedActionOrdinal five = 13,
           lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
             @{fst fixtureDictionaries} 4 (registry (actionBeforeState four)) = Nothing,
           lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
             @{fst fixtureDictionaries} 5 (registry (actionBeforeState five)) = Nothing,
           DGamma.CP3.rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit)
             (snd fixtureDictionaries) (publishingRoot True) (actionBeforeState four) = True,
           EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
             (appendTransitions past tail) 5 (publishingRoot False) five))) ->
      PublisherPlacements (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) roster))
    onBase past pastCount roster readFirst readBoth = case readFirst (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) roster) of
      (birthFour ** (earliestFour, freshFour, fourAt)) => case readBoth (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) roster) of
        (_ ** birthFive ** (_, fiveAt, _, freshFive, _, earliestFive)) =>
          placeBothAtNativeRoster past pastCount roster birthFour birthFive earliestFour earliestFive freshFour freshFive fourAt fiveAt
