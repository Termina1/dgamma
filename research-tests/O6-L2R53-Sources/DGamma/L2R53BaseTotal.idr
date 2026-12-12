module DGamma.L2R53BaseTotal

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R53CanonicalCall
import DGamma.L2R53TotalChecker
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

%default total
%unbound_implicits off

||| CP3's totality on the two actual base traces, stopping at their ordered
||| root insertions. In particular these roots are still inactive here.
public export
0 publishingBaseTotal :
  (TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute)),
   TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (canonicalWhole publishingReadySource (DPair.fst (DPair.snd publishingCanonicalCall))))
publishingBaseTotal =
  (appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
    siblingPrefix (releaseRouteTrace publishingOriginalRoute) publishingPrefixTotal
    (releaseComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) publishingOriginalRoute),
   actualReturn (DPair.fst (DPair.snd publishingCanonicalCall)))
  where
  0 actualReturn : (actual : CanonicalReleaseReturn publishingReadySource) ->
    TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
      (canonicalWhole publishingReadySource actual)
  actualReturn (_ ** native) = appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ownerRosterTape siblingParentStem) (releaseRouteTrace (reorderedRoute (nativeReturn native)))
    (replace {p = \run => TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) run}
      (sym parentStemAsPrefix) publishingPrefixTotal)
    (releaseComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) (reorderedRoute (nativeReturn native)))
