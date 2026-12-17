module DGamma.L2R54ReturnedRootFiveBase

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R44SourceChoice
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot

import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53TotalChecker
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

||| Read Root5 from the route contained in the actual successful R53 call.
||| Preserve that very result and its T10 native-base totality. Neither the
||| selected actor nor its removal word is supplied or equated to an old one.
export
0 returnedRootFiveBase :
  (returned : CanonicalReleaseReturn publishingReadySource **
    (normalizeCanonicalRelease publishingReadySource = Just returned,
     lookupFiber @{fst fixtureDictionaries} 5
       (registry (canonicalDestination publishingReadySource returned)) =
       Just (freshFiber (publishingRoot False) Root),
     registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries}
       (canonicalDestination publishingReadySource returned) = True,
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (canonicalWhole publishingReadySource returned)))
returnedRootFiveBase = observe (DPair.fst (DPair.snd publishingCanonicalCall))
  (fst (snd (DPair.snd (DPair.snd publishingCanonicalCall))))
  (snd publishingBaseTotal)
  where
    0 observe : (returned : CanonicalReleaseReturn publishingReadySource) ->
      (0 call : normalizeCanonicalRelease publishingReadySource = Just returned) ->
      (0 base : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
        (canonicalWhole publishingReadySource returned)) ->
      (result : CanonicalReleaseReturn publishingReadySource **
        (normalizeCanonicalRelease publishingReadySource = Just result,
         lookupFiber @{fst fixtureDictionaries} 5
           (registry (canonicalDestination publishingReadySource result)) =
           Just (freshFiber (publishingRoot False) Root),
         registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries}
           (canonicalDestination publishingReadySource result) = True,
         TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
           (canonicalWhole publishingReadySource result)))
    observe (actor ** actual) call base =
      case lastPublisherInsertion (reorderedRoute (nativeReturn actual)) of
        (found, valid) => ((actor ** actual) ** (call, found, valid, base))
