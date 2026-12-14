module DGamma.L2R61ReturnedSharedChildHistory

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
import DGamma.L2R33ReachedRegistration
import DGamma.L2R38SharedHistory

%default total
%unbound_implicits off

||| Identify the unchanged real registration stem on any checked returned
||| lifecycle continuation. The physical routed tail and each lifecycle
||| edge are child-birth-free by construction, not endpoint absence.
export
0 returnedSharedChildHistory : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {0 roster : List Nat} -> {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster
    (canonicalDestination publishingReadySource actual) end) ->
  SharedNoChildFrame siblingPrefix (appendTransitions (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
returnedSharedChildHistory (anchor ** actual) life = appendNoChildFrameLife
  (MkSharedNoChildFrame (releaseRouteTrace (reorderedRoute (nativeReturn actual)))
    (cong (\past => appendTransitions past (releaseRouteTrace (reorderedRoute (nativeReturn actual)))) (sym parentStemAsPrefix))
    (releaseRouteChildFree (reorderedRoute (nativeReturn actual)))) life
