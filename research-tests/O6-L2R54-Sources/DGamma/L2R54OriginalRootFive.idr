module DGamma.L2R54OriginalRootFive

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

%default total
%unbound_implicits off

||| Extend the genuine original ordered-insert base by a native Root5
||| Begin and publishing Finish, and certify every acting-owner boundary.
export
0 originalRootFivePublication :
  (life : PublishedRootLife 5 False (publishingRootCut 2) **
    TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
        (rootFivePublicationTape life)))
originalRootFivePublication = close (publisherRootFiveLifeAtRoute publishingOriginalRoute)
  where
    0 close : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
      (result : PublishedRootLife 5 False (publishingRootCut 2) **
        TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
            (rootFivePublicationTape result)))
    close life = (life ** appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
      (rootFivePublicationTape life) (fst publishingBaseTotal) (pubTotal life))
