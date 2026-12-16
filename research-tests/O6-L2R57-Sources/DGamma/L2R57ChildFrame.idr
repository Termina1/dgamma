module DGamma.L2R57ChildFrame

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R44CanonicalCompare
import DGamma.L2R45RouteFrame
import DGamma.L2R45Survivor
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R56PublisherForeignPair

import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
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
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R35LeafSuffix
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R56PublisherWindows
import DGamma.L2R56RoutedPublishers
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R33LeafBlocks
import DGamma.L2R39CellReadback
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39LeafBlock
import DGamma.L2R47Route
import DGamma.L2R56ReturnedParentFrame
import DGamma.L2R56ReturnedParentAttachment

%default total
%unbound_implicits off

||| Follow Child3's source cell through the actual returned itinerary and
||| both checked publisher lives. Child3's exclusion from removals follows
||| from the interpreter's order evidence, not from either final registry.
export
0 childFreshAfterPublishers : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  lookupFiber @{fst fixtureDictionaries} 3 (registry (pubEnd secondLife)) =
    Just (freshFiber (siblingProgram []) (ChildOf 0))
childFreshAfterPublishers (actor ** native) firstLife secondLife = trans
  (foreignAcrossPublishers 3 notFive notFour firstLife secondLife)
  (trans (releasesAndRootsKeepLookup (fst fixtureDictionaries) (snd fixtureDictionaries)
    3 outsideRemoved outsideRoots (reorderedRoute (nativeReturn native))) neutralChildAtSource)
  where
    0 notFive : Not (the Nat 3 = 5)
    notFive Refl impossible

    0 notFour : Not (the Nat 3 = 4)
    notFour Refl impossible

    0 notOriginal : Not (Elem (the Nat 3) [1,2])
    notOriginal Here impossible
    notOriginal (There Here) impossible
    notOriginal (There (There later)) = absurd later

    0 outsideRemoved : Not (Elem (the Nat 3) (canonicalWord publishingReadySource (actor ** native)))
    outsideRemoved present = notOriginal
      (originalOrderMember (canonicalResultOrder publishingReadySource (actor ** native)) present)

    0 outsideRoots : Not (Elem (the Nat 3) [4,5])
    outsideRoots Here impossible
    outsideRoots (There Here) impossible
    outsideRoots (There (There later)) = absurd later
