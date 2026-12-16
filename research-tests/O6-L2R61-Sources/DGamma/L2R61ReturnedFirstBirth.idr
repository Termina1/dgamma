module DGamma.L2R61ReturnedFirstBirth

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
import DGamma.L2R61FirstBirthAfterReturnedRemove

%default total
%unbound_implicits off

||| Root4's earliestness on the actual returned route follows from the
||| last Remove episode. This is stronger than just availability at 12.
export
0 returnedFirstBirth : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (future : Transitions (canonicalDestination publishingReadySource actual) last) ->
  (birth : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True))
    (appendTransitions (canonicalWhole publishingReadySource actual) future) **
    (EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions (canonicalWhole publishingReadySource actual) future) 4 (publishingRoot True) birth,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
       @{fst fixtureDictionaries} 4 (registry (actionBeforeState birth)) = Nothing,
     locatedActionOrdinal birth = 12))
returnedFirstBirth (anchor ** native) future =
  case firstBirthAfterReturnedRemove publishingReadySource (anchor ** native) future of
    (birth ** (earliest, fresh, count)) => (birth ** (earliest, fresh, trans count physical))
  where
    0 stemLength : transitionCount (ownerRosterTape siblingParentStem) = 10
    stemLength = trans (cong transitionCount parentStemAsPrefix) Refl

    0 physical : transitionCount (ownerRosterTape siblingParentStem) +
      length (rankedActors (rankedPeers (computedWord native)) ++ [anchor]) = 12
    physical = trans (cong (\n => n + length (rankedActors (rankedPeers (computedWord native)) ++ [anchor])) stemLength)
      (cong (10 +) (sym (releaseOrderLength (anchoredReleaseScript anchor (computedWord native)))))
