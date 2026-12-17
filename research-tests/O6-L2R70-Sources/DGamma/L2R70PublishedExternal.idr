module DGamma.L2R70PublishedExternal

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R42Presentations
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R54OriginalRootFive
import DGamma.L2R54ReturnedRootFive
import DGamma.L2R70BaseExternal
import DGamma.L2R70SkipPublication

%default total
%unbound_implicits off

||| Literal same external orchestration of the two independently reached
||| R54 publications, retaining the actual successful normalization call.
export
0 publishedExternal :
  (oldLife : PublishedRootLife 5 False (publishingRootCut 2) **
   returned : CanonicalReleaseReturn publishingReadySource **
   newLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
   (normalizeCanonicalRelease publishingReadySource = Just returned,
    SameExternalOrchestration (fst fixtureDictionaries)
      (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute)) (rootFivePublicationTape oldLife))
      (appendTransitions (canonicalWhole publishingReadySource returned) (rootFivePublicationTape newLife))))
publishedExternal = case originalRootFivePublication of
  (original ** _) => case returnedRootFivePublication of
    (returned ** reached ** (called, _)) => (original ** returned ** reached ** (called,
      sameExternalAppendSpike (fst fixtureDictionaries) (baseExternal returned) (publicationPair original reached)))
  where
    0 publicationPair : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (old : PublishedRootLife 5 False a) -> (new : PublishedRootLife 5 False b) ->
      SameExternalOrchestration (fst fixtureDictionaries) (rootFivePublicationTape old) (rootFivePublicationTape new)
    publicationPair old new = skipPublication old NoTransitions
      (reverseExternalMatching (skipPublication new NoTransitions SameExternalOrchestrationEnd))
