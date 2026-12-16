module DGamma.L2R45Call

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.Fin
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R44Priority
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalCompare
import DGamma.L2R45Source

%default total
%unbound_implicits off

||| Tie the exact native value to R44's own Maybe call. The overlap is
||| used only to establish success: the algorithm chooses the actor.
public export
0 siblingCanonicalCall :
  (selected : ReleaseAnchorChoice (fst fixtureDictionaries) (registry (siblingState 10)) (anchorComponent True) [1,2] **
   returned : CanonicalReleaseReturn siblingReadySource **
    (chooseReleaseAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
      (registry (siblingState 10)) (anchorComponent True) [1,2] = Just selected,
     normalizeCanonicalRelease siblingReadySource = Just returned,
     DPair.fst returned = DPair.fst (Subset.fst selected)))
siblingCanonicalCall = canonicalCallReturns siblingReadySource 1 Here siblingTrueOverlap

||| A projection of the proof-bearing value from the actual call above.
public export
0 siblingReturned : CanonicalReleaseReturn siblingReadySource
siblingReturned = DPair.fst (DPair.snd siblingCanonicalCall)

||| The equality identifies this exact candidate, not an arbitrary
||| route with the same actors or the same root list.
export
0 siblingExactReturn : normalizeCanonicalRelease siblingReadySource = Just siblingReturned
siblingExactReturn = fst (snd (DPair.snd (DPair.snd siblingCanonicalCall)))
