module DGamma.L2R56OriginalWindows

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native

import DGamma.L2R53ReadySource
import DGamma.L2R53BaseTotal
import DGamma.L2R53TotalChecker
import DGamma.L2R53NativePublisher
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape

import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53CanonicalCall
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R53Publisher
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R44SourceChoice

import DGamma.L2R35LeafSuffix
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention

import DGamma.L2R56OriginalPublishers
import DGamma.L2R56PublisherWindows
import DGamma.L2R56RoutedPublishers

%default total
%unbound_implicits off

||| Two exact selected windows, their order, and the CP3 totality of
||| the very same closed original splice. Both active keys remain visible.
export
0 originalPublisherWindows :
  (firstLife : PublishedRootLife 5 False (publishingRootCut 2) **
   secondLife : PublishedRootLife 4 True (pubEnd firstLife) **
    (lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) = Just (pubCell firstLife),
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (appendTransitions
         (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
         (rootFivePublicationTape firstLife))
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
           (publisherSingleton 4 secondLife))),
     AdjacentPublisherWindows (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
       firstLife secondLife))
originalPublisherWindows = case originalPublishers of
  (firstLife ** secondLife ** (retained, totality)) =>
    (firstLife ** secondLife ** (retained, totality,
      publisherWindowsOnRoute publishingOriginalRoute firstLife secondLife))
