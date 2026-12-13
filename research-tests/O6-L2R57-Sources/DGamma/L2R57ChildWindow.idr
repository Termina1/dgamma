module DGamma.L2R57ChildWindow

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

import DGamma.L2R48BoundWindows
import DGamma.L2R57ChildHistory
import DGamma.L2R57ChildLife

import DGamma.L2R53ReplaceRootSuffix

import DGamma.L2R34Release

%default total
%unbound_implicits off

||| Locate Child3's terminal block using the supplied indexed returned route
||| and checked publisher and Child3 lives. L2R56ReturnedPublishers.returnedPublishers
||| supplies the literal R05 Just witness; this function does not bind it.
export
0 locateReturnedChild : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  WindowAtNativeCuts 3
    (appendTransitions (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))
    (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
    (appendTransitions (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))
locateReturnedChild actual firstLife secondLife life = locateTerminalWithCuts 3 past (childPair life)
  (childHasNoEarlierLife actual firstLife secondLife) (snd live) (fst live)
  where
    0 past : Transitions (siblingState 0) (pubEnd secondLife)
    past = appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))

    0 live : (supportedActiveAt @{fst fixtureDictionaries} 3 (childReached life) = True,
              installedAt @{fst fixtureDictionaries} 3 (childReached life) = True)
    live = activeInstalledAtFromCell (fst fixtureDictionaries) 3 (childReached life)
      (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
      (childActiveRow life) Refl
