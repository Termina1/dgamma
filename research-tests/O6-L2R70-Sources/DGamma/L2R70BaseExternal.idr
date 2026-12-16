module DGamma.L2R70BaseExternal

import Data.DPair
import Data.Fin
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

%default total
%unbound_implicits off

||| Use the normalizer's actual external trace witness before either
||| branch starts its independently checked Root5 publication.
export
0 baseExternal : (returned : CanonicalReleaseReturn publishingReadySource) ->
  SameExternalOrchestration (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
    (canonicalWhole publishingReadySource returned)
baseExternal (selected ** actual) = changeStem siblingPrefix parentStemAsPrefix
  where
    0 changeStem : (nativeStem : Transitions (siblingState 0) (siblingState 10)) ->
      (0 exact : ownerRosterTape siblingParentStem = nativeStem) ->
      SameExternalOrchestration (fst fixtureDictionaries)
        (appendTransitions nativeStem (releaseRouteTrace publishingOriginalRoute))
        (canonicalWhole publishingReadySource (selected ** actual))
    changeStem _ Refl = fst (normalizedObservations actual)
