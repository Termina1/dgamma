module DGamma.L2R54ReturnedRootFive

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

%default total
%unbound_implicits off

||| The result remains indexed by the same normalized base that actually
||| returned. Append the new checked two-edge publisher life only there.
export
0 returnedRootFivePublication :
  (returned : CanonicalReleaseReturn publishingReadySource **
   life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
    (normalizeCanonicalRelease publishingReadySource = Just returned,
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (canonicalWhole publishingReadySource returned)
         (rootFivePublicationTape life))))
returnedRootFivePublication =
  case returnedRootFiveBase of
    (returned ** (normalized, _, _, base)) => publishAt returned normalized base
  where
    0 publishAt : (actual : CanonicalReleaseReturn publishingReadySource) ->
      (0 called : normalizeCanonicalRelease publishingReadySource = Just actual) ->
      (0 base : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
        (canonicalWhole publishingReadySource actual)) ->
      (result : CanonicalReleaseReturn publishingReadySource **
       life : PublishedRootLife 5 False (canonicalDestination publishingReadySource result) **
        (normalizeCanonicalRelease publishingReadySource = Just result,
         TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
           (appendTransitions (canonicalWhole publishingReadySource result)
             (rootFivePublicationTape life))))
    publishAt (actor ** native) called base =
      close (publisherRootFiveLifeAtRoute (reorderedRoute (nativeReturn native)))
      where
        0 close : (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource (actor ** native))) ->
          (result : CanonicalReleaseReturn publishingReadySource **
           publisher : PublishedRootLife 5 False (canonicalDestination publishingReadySource result) **
            (normalizeCanonicalRelease publishingReadySource = Just result,
             TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
               (appendTransitions (canonicalWhole publishingReadySource result)
                 (rootFivePublicationTape publisher))))
        close life = ((actor ** native) ** life ** (called,
          appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
            (canonicalWhole publishingReadySource (actor ** native))
            (rootFivePublicationTape life) base (pubTotal life)))
