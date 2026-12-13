module DGamma.L2R56ReturnedPublishers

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

%default total
%unbound_implicits off

||| Append Root5 then Root4 only to the same value actually returned by R05.
||| No extra normalizer call, removal-word equation or actor choice is used.
public export
0 returnedPublishers :
  (returned : CanonicalReleaseReturn publishingReadySource **
   firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
   secondLife : PublishedRootLife 4 True (pubEnd firstLife) **
    (normalizeCanonicalRelease publishingReadySource = Just returned,
     lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) = Just (pubCell firstLife),
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (appendTransitions (canonicalWhole publishingReadySource returned)
         (rootFivePublicationTape firstLife))
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
           (publisherSingleton 4 secondLife)))))
returnedPublishers =
  case returnedRootFiveBase of
    (returned ** (called, _, _, baseTotal)) => atReturn returned called baseTotal
  where
    Result : Type
    Result =
      (returned : CanonicalReleaseReturn publishingReadySource **
       firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
       secondLife : PublishedRootLife 4 True (pubEnd firstLife) **
        (normalizeCanonicalRelease publishingReadySource = Just returned,
         lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) = Just (pubCell firstLife),
         TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
           (appendTransitions (appendTransitions (canonicalWhole publishingReadySource returned)
             (rootFivePublicationTape firstLife))
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
               (publisherSingleton 4 secondLife)))))

    0 atReturn : (actual : CanonicalReleaseReturn publishingReadySource) ->
      (0 called : normalizeCanonicalRelease publishingReadySource = Just actual) ->
      (0 baseTotal : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
        (canonicalWhole publishingReadySource actual)) -> Result
    atReturn (actor ** native) called baseTotal =
      continue (publisherRootFiveLifeAtRoute (reorderedRoute (nativeReturn native)))
      where
        0 base : Transitions (siblingState 0) (canonicalDestination publishingReadySource (actor ** native))
        base = canonicalWhole publishingReadySource (actor ** native)

        0 continue : (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource (actor ** native))) -> Result
        continue firstLife = close (rootFourLifeAfterFive (reorderedRoute (nativeReturn native)) firstLife)
          where
            0 throughFive : Transitions (siblingState 0) (pubEnd firstLife)
            throughFive = appendTransitions base (rootFivePublicationTape firstLife)

            0 close : (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) -> Result
            close secondLife = ((actor ** native) ** firstLife ** secondLife **
              (called, snd (rootFiveSurvivesFour firstLife secondLife),
              appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
                throughFive (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))
                (appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
                  base (rootFivePublicationTape firstLife) baseTotal (pubTotal firstLife))
                (pubTotal secondLife)))
