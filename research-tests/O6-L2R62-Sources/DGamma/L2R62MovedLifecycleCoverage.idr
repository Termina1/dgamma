module DGamma.L2R62MovedLifecycleCoverage

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionPremiseSplit
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildLife
import DGamma.L2R57ChildFrame
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61ReturnedRosterExchange
import DGamma.L2R39ParentStem
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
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
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildTape
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads
import DGamma.L2R60WholeReleasePrefixCut
import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix
import DGamma.CP4RuntimeBindings
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62NativeLifecycleOwnersAppend
import DGamma.L2R62RouteLifecycleOwnersEmpty
import Data.Nat
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62ThreeNativeLifeWord
import DGamma.L2R62LifeColumnDebt
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AttachedFixtureOrder
import DGamma.L2R62ReturnedBaseLifecycleWord
import DGamma.L2R62CoverageFromLifecycleOwners

%default total
%unbound_implicits off

||| Coverage of every physical lifecycle edge of the moved schedule,
||| including Parent0's earlier three advances. This is not a proof
||| that this roster linearizes the final state's support relation.
export
0 movedLifecycleCoverage : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {0 final : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,3,4]
    (canonicalDestination publishingReadySource actual) final) ->
  LifecycleActorsCovered [0,5,3,4] (appendTransitions (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
movedLifecycleCoverage actual life = coverageFromLifecycleOwners [0,5,3,4]
  (appendTransitions (canonicalWhole publishingReadySource actual) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
  (replace {p = All (\actor => Elem actor [0,5,3,4])} (sym reachedWord) witness)
  where
    0 reachedWord : nativeLifecycleOwners (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) = [0,0,0,0,5,5,3,3,4,4]
    reachedWord = trans (nativeLifecycleOwnersAppend (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
      (trans (cong (nativeLifecycleOwners (canonicalWhole publishingReadySource actual) ++)
        (threeNativeLifeWord (readThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
        (cong (++ [5,5,3,3,4,4]) (returnedBaseLifecycleWord actual)))

    0 witness : All (\actor => Elem actor (the (List Nat) [0,5,3,4])) [0,0,0,0,5,5,3,3,4,4]
    witness = Here :: Here :: Here :: Here :: There Here :: There Here ::
      There (There Here) :: There (There Here) :: There (There (There Here)) :: There (There (There Here)) :: []
