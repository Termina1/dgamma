module DGamma.L2R45CallFacts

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
import DGamma.L2R45Call

%default total
%unbound_implicits off

||| Read the operational actor from the actual result, using the
||| already checked source selector readback rather than rewriting tapes.
export
0 siblingReturnedActor : DPair.fst siblingReturned = 1
siblingReturnedActor = trans (snd (snd (DPair.snd (DPair.snd siblingCanonicalCall))))
  (trans (sym (payloadActor (DPair.fst siblingCanonicalCall)))
    (cong fst (justInjective (trans (sym observedSelection) siblingSelectionObserved))))
  where
    0 payload : ReleaseAnchorChoice (fst fixtureDictionaries) (registry (siblingState 10)) (anchorComponent True) [1,2] -> (Nat, Bool)
    payload (Element (actor ** hit) _) = (actor, sharedKey hit)
    0 payloadActor : (selected : ReleaseAnchorChoice (fst fixtureDictionaries)
      (registry (siblingState 10)) (anchorComponent True) [1,2]) ->
      fst (payload selected) = DPair.fst (Subset.fst selected)
    payloadActor (Element (actor ** hit) _) = Refl
    0 observedSelection : map payload (chooseReleaseAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
      (registry (siblingState 10)) (anchorComponent True) [1,2]) = Just (payload (DPair.fst siblingCanonicalCall))
    observedSelection = cong (map payload) (fst (DPair.snd (DPair.snd siblingCanonicalCall)))

||| The actual native packet's independently read blocked key is True.
||| Membership is in its fixed Root4 declaration, not a held-key input.
export
0 siblingReturnedKey : blockedKey (DPair.snd siblingReturned) = True
siblingReturnedKey = onlyTrue (snd (snd (DPair.snd (sourceBlocker (DPair.snd siblingReturned)))))
  where
    0 onlyTrue : {0 key : Bool} -> Elem key [True] -> key = True
    onlyTrue Here = Refl
    onlyTrue (There nil) = absurd nil
