module DGamma.L2R56OriginalPublishers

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

%default total
%unbound_implicits off

||| Append both true native publisher lives to the actual changed original
||| base. The False cell from the first life survives the second, and every
||| acting owner boundary on the entire splice is certified by CP3.
public export
0 originalPublishers :
  (firstLife : PublishedRootLife 5 False (publishingRootCut 2) **
   secondLife : PublishedRootLife 4 True (pubEnd firstLife) **
    (lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) = Just (pubCell firstLife),
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (appendTransitions
         (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
         (rootFivePublicationTape firstLife))
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
           (publisherSingleton 4 secondLife)))))
originalPublishers = continue (publisherRootFiveLifeAtRoute publishingOriginalRoute)
  where
    0 base : Transitions (siblingState 0) (publishingRootCut 2)
    base = appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute)

    0 continue : (firstLife : PublishedRootLife 5 False (publishingRootCut 2)) ->
      (first : PublishedRootLife 5 False (publishingRootCut 2) **
       second : PublishedRootLife 4 True (pubEnd first) **
        (lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd second)) = Just (pubCell first),
         TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
           (appendTransitions (appendTransitions base (rootFivePublicationTape first))
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
               (publisherSingleton 4 second)))))
    continue firstLife = close (rootFourLifeAfterFive publishingOriginalRoute firstLife)
      where
        0 throughFive : Transitions (siblingState 0) (pubEnd firstLife)
        throughFive = appendTransitions base (rootFivePublicationTape firstLife)

        0 close : (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
          (first : PublishedRootLife 5 False (publishingRootCut 2) **
           second : PublishedRootLife 4 True (pubEnd first) **
            (lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd second)) = Just (pubCell first),
             TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
               (appendTransitions (appendTransitions base (rootFivePublicationTape first))
                 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
                   (publisherSingleton 4 second)))))
        close secondLife = (firstLife ** secondLife ** (snd (rootFiveSurvivesFour firstLife secondLife),
          appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
            throughFive (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))
            (appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
              base (rootFivePublicationTape firstLife) (fst publishingBaseTotal) (pubTotal firstLife))
            (pubTotal secondLife)))
