module DGamma.L2R59CompleteReturnedRoster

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
import DGamma.L2R57ChildLife
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R58PublisherChildTape

%default total
%unbound_implicits off

||| Produce the complete [5,4,3] checked lifecycle suffix of the actual
||| returned publisher run. R56 supplies literal R05 Just unchanged;
||| R57 computes Child3's life. CP3 totality covers their exact one tape.
export
0 completeReturnedPublisherRoster :
  (actual : CanonicalReleaseReturn publishingReadySource **
   firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual) **
   secondLife : PublishedRootLife 4 True (pubEnd firstLife) **
   life : ChildThreeLife (pubEnd secondLife) **
    (normalizeCanonicalRelease publishingReadySource = Just actual,
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (canonicalWhole publishingReadySource actual)
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
           (publisherChildLeafRoster firstLife secondLife life)))))
completeReturnedPublisherRoster = case returnedPublishers of
  (actual ** firstLife ** secondLife ** (called, _, throughFour)) =>
    close actual firstLife secondLife (childLifeAfterPublishers actual firstLife secondLife) called throughFour
  where
    0 Result : Type
    Result = (actual : CanonicalReleaseReturn publishingReadySource **
      firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual) **
      secondLife : PublishedRootLife 4 True (pubEnd firstLife) ** life : ChildThreeLife (pubEnd secondLife) **
        (normalizeCanonicalRelease publishingReadySource = Just actual,
         TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
           (appendTransitions (canonicalWhole publishingReadySource actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
               (publisherChildLeafRoster firstLife secondLife life)))))

    0 close : (actual : CanonicalReleaseReturn publishingReadySource) ->
      (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
      (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
      (life : ChildThreeLife (pubEnd secondLife)) ->
      (0 called : normalizeCanonicalRelease publishingReadySource = Just actual) ->
      (0 checked : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
        (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual) (rootFivePublicationTape firstLife))
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))) -> Result
    close actual firstLife secondLife life called checked =
      (actual ** firstLife ** secondLife ** life ** (called,
        replace {p = TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)}
          (sym (publisherChildTapeAlignment actual firstLife secondLife life))
          (appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
            (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual) (rootFivePublicationTape firstLife))
              (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)) checked (childTotal life))))
