module DGamma.L2R53CanonicalCall

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R34Native
import DGamma.L2R23ChainWord
import DGamma.L2R27Program
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleasePhase
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

%default total
%unbound_implicits off

||| The old cut's actual overlap witnesses success, not the output choice.
||| The unchanged provision record lets that witness address the new root.
public export
0 publishingCanonicalCall :
  (selected : ReleaseAnchorChoice (fst fixtureDictionaries) (registry (siblingState 10)) (publishingRoot True) [1,2] **
   returned : CanonicalReleaseReturn publishingReadySource **
    (chooseReleaseAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
      (registry (siblingState 10)) (publishingRoot True) [1,2] = Just selected,
     normalizeCanonicalRelease publishingReadySource = Just returned,
     DPair.fst returned = DPair.fst (Subset.fst selected)))
publishingCanonicalCall = canonicalCallReturns publishingReadySource 1 Here
  (MkSourceOverlap (sharedKey siblingTrueOverlap) (sourceFiber siblingTrueOverlap)
    (lookupFound siblingTrueOverlap) (provisionOfActor siblingTrueOverlap) (provisionOfRoot siblingTrueOverlap))
