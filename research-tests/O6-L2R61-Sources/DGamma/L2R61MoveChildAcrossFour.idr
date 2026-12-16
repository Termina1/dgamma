module DGamma.L2R61MoveChildAcrossFour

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
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildFrame
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61EmptyHostLife
import DGamma.L2R61TruePublisherHostLife
import DGamma.L2R61MoveCheckedHostLife

%default total
%unbound_implicits off

||| Move the actual Child3 life to before Root4's life, retaining the
||| checked Root5 pair. Starting rows and the monitor come from the reached
||| old cuts. The target's checks and endpoint are computed by the exchange.
export
0 moveChildAcrossFour : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (four : PublishedRootLife 4 True (pubEnd five)) -> (child : ChildThreeLife (pubEnd four)) ->
  (newEnd : SystemState Nat Bool (\_ => Unit) Unit String **
    (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,3,4]
      (canonicalDestination publishingReadySource actual) newEnd,
     runtimeSnapshot (childReached child) = runtimeSnapshot newEnd))
moveChildAcrossFour (anchor ** native) five four child =
  case atSource (pubEnd five) (snd (rootFourAcrossFive (reorderedRoute (nativeReturn native)) five))
    (trans (sym (publisherLifeForeignCell 3 childNotFour four)) (childFreshAfterPublishers (anchor ** native) five four))
    (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5)
      (pubOpened five) (pubEnd five) LFinishTag (pubFinished five))
    (LeafLifeThen 4 (pubBegan four) (pubFinished four) (childPair child)) of
      (end ** (moved, exact)) => (end ** (LeafLifeThen 5 (pubBegan five) (pubFinished five) moved, exact))
  where
    0 childNotFour : Not (the Nat 3 = 4)
    childNotFour Refl impossible

    0 fourNotChild : Not (the Nat 4 = 3)
    fourNotChild Refl impossible

    0 atSource : (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 foundFour : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 4 (registry source) = Just (freshFiber (publishingRoot True) Root)) ->
      (0 foundChild : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 3 (registry source) = Just (freshFiber (siblingProgram []) (ChildOf 0))) ->
      (0 valid : registryWellFormed {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} @{snd fixtureDictionaries} source = True) ->
      (old : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4,3] source (childReached child)) ->
      (end : SystemState Nat Bool (\_ => Unit) Unit String **
        (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3,4] source end,
         runtimeSnapshot (childReached child) = runtimeSnapshot end))
    atSource (MkSystemState () cells) foundFour foundChild valid old = case truePublisherHostLife 4 of
      (publisher ** (initial, _)) => moveCheckedHostLife publisher
        (emptyHostLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3 () (ChildOf 0) (MkCoeffectSpec [] UniqueNil))
        cells fourNotChild (trans foundFour (cong Just (sym initial))) foundChild valid old
