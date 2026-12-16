module DGamma.L2R57ChildHistory

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33LeafBlocks
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R39LeafBlock
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R47Route
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton

import DGamma.L2R41ReleaseInterpreter

import DGamma.Metatheory
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R44SourceChoice
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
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
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R56PublisherWindows
import DGamma.L2R56RoutedPublishers
import DGamma.L2R44CanonicalCompare
import DGamma.L2R45RouteFrame
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R39CellReadback
import DGamma.L2R39ExtendedWindow
import DGamma.L2R56PublisherForeignPair
import DGamma.L2R56ReturnedParentFrame
import DGamma.L2R56ReturnedParentAttachment

%default total
%unbound_implicits off

||| No prior Child3 lifecycle on this actual tape. The routed prefix is
||| covered by Parent0; each added publisher is covered by its own actor.
||| This is event coverage, not a conclusion drawn from a fresh cell.
export
0 childHasNoEarlierLife : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  NoLifecycleBy 3
    (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
childHasNoEarlierLife (actor ** native) firstLife secondLife = appendNoActorLife
  (appendNoActorLife
    (replace {p = \run => NoLifecycleBy 3 run}
      (cong (\segment => appendTransitions segment (releaseRouteTrace (reorderedRoute (nativeReturn native))))
        (sym parentStemAsPrefix))
      (noOutsideActorLife (noActorInOnly notParent)
        (coverRoutedPrefix Here (reorderedRoute (nativeReturn native)))))
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3
      (noActorInOnly notFive) (publisherSingleton 5 firstLife)))
  (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3
    (noActorInOnly notFour) (publisherSingleton 4 secondLife))
  where
    0 notParent : Not (the Nat 3 = 0)
    notParent Refl impossible

    0 notFive : Not (the Nat 3 = 5)
    notFive Refl impossible

    0 notFour : Not (the Nat 3 = 4)
    notFour Refl impossible
