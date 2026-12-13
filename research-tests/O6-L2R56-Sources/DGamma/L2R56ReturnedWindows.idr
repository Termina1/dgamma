module DGamma.L2R56ReturnedWindows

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
import DGamma.L2R56PublisherWindows
import DGamma.L2R56RoutedPublishers

%default total
%unbound_implicits off

||| Both exact windows and their order on the same closed R05 return
||| that produced the two checked publisher lives and whole CP3 totality.
export
0 returnedPublisherWindows :
  (returned : CanonicalReleaseReturn publishingReadySource **
   firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
   secondLife : PublishedRootLife 4 True (pubEnd firstLife) **
    (normalizeCanonicalRelease publishingReadySource = Just returned,
     lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) = Just (pubCell firstLife),
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (appendTransitions (canonicalWhole publishingReadySource returned)
         (rootFivePublicationTape firstLife))
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
           (publisherSingleton 4 secondLife))),
     AdjacentPublisherWindows (canonicalWhole publishingReadySource returned) firstLife secondLife))
returnedPublisherWindows = case returnedPublishers of
  (returned ** firstLife ** secondLife ** (called, retained, totality)) =>
    (returned ** firstLife ** secondLife ** (called, retained, totality, place returned firstLife secondLife))
  where
    0 place : (actual : CanonicalReleaseReturn publishingReadySource) ->
      (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
      (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
      AdjacentPublisherWindows (canonicalWhole publishingReadySource actual) firstLife secondLife
    place (actor ** native) firstLife secondLife = replace
      {p = \run => AdjacentPublisherWindows run firstLife secondLife}
      (cong (\segment => appendTransitions segment (releaseRouteTrace (reorderedRoute (nativeReturn native))))
        (sym parentStemAsPrefix))
      (publisherWindowsOnRoute (reorderedRoute (nativeReturn native)) firstLife secondLife)
