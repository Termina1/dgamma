module DGamma.L2R56ReturnedParentFrame

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R44CanonicalCompare
import DGamma.L2R45RouteFrame
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

%default total
%unbound_implicits off

||| The actual returned release program preserves the full Parent0 cell:
||| a release member would have to be in the source roster [1,2], and
||| both checked root births are foreign. No selected actor is fixed.
export
0 returnedParentAtReleaseEnd : (actual : CanonicalReleaseReturn publishingReadySource) ->
  lookupFiber @{fst fixtureDictionaries} 0 (registry (canonicalDestination publishingReadySource actual)) =
    Just (siblingFrame 3)
returnedParentAtReleaseEnd (actor ** native) = trans
  (releasesAndRootsKeepLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 0 outsideRemoved outsideRoots
    (reorderedRoute (nativeReturn native))) Refl
  where
    0 notOriginal : Not (Elem (the Nat 0) [1,2])
    notOriginal Here impossible
    notOriginal (There Here) impossible
    notOriginal (There (There later)) = absurd later

    0 outsideRemoved : Not (Elem (the Nat 0) (canonicalWord publishingReadySource (actor ** native)))
    outsideRemoved present = notOriginal
      (originalOrderMember (canonicalResultOrder publishingReadySource (actor ** native)) present)

    0 outsideRoots : Not (Elem (the Nat 0) [4,5])
    outsideRoots Here impossible
    outsideRoots (There Here) impossible
    outsideRoots (There (There later)) = absurd later
