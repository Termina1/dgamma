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

||| The actual result places selected Child1 last. Its script gives the
||| length and original membership; the rebuilt physical roster excludes
||| repetition. These facts identify the returned word independently of
||| any proof spine from the historical R38 BA execution.
export
0 siblingReturnedWord : canonicalWord siblingReadySource siblingReturned = [2,1]
siblingReturnedWord = atOne siblingReturned siblingReturnedActor
  where
    0 fromSource : (n : Nat) -> (0 fresh : Not (Elem n [1])) ->
      (0 member : Elem n [1,2]) -> [n,1] = [2,1]
    fromSource _ fresh Here = absurd (fresh Here)
    fromSource _ fresh (There Here) = Refl
    fromSource _ fresh (There (There nil)) = absurd nil
    0 twoWord : (peers : List Nat) ->
      (0 size : length (peers ++ [1]) = 2) ->
      (0 roster : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) 0 (registry (siblingState 10)) (peers ++ [1])) ->
      (0 script : ReleaseOrder [1,2] (peers ++ [1])) -> peers ++ [1] = [2,1]
    twoWord [] Refl _ _ impossible
    twoWord [_,_] Refl _ _ impossible
    twoWord (_ :: _ :: _ :: _) Refl _ _ impossible
    twoWord [head] size (LeafRosterMore _ noRepeat _) script = fromSource head noRepeat (originalOrderMember script Here)
    0 atOne : (result : CanonicalReleaseReturn siblingReadySource) ->
      (0 chosen : DPair.fst result = 1) -> canonicalWord siblingReadySource result = [2,1]
    atOne (_ ** result) Refl = twoWord (rankedActors (rankedPeers (computedWord result)))
      (sym (releaseOrderLength (anchoredReleaseScript 1 (computedWord result))))
      (reorderedRoster (nativeReturn result))
      (anchoredReleaseScript 1 (computedWord result))

||| The root structural phase family and total distance zero arise at
||| cut 10+2, on the whole actual returned R44 tape.
export
0 siblingPhasesAt12 : QuietPrefixReachedPhases Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) [(4, anchorComponent True), (5, anchorComponent False)]
  (canonicalWhole siblingReadySource siblingReturned) 12
siblingPhasesAt12 = replace
  {p = QuietPrefixReachedPhases Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) [(4, anchorComponent True), (5, anchorComponent False)]
    (canonicalWhole siblingReadySource siblingReturned)}
  cutExact (canonicalPhasesAtOriginalCut siblingReadySource siblingReturned)
  where
    0 cutExact : transitionCount (ownerRosterTape siblingParentStem) + length (the (List Nat) [1,2]) = 12
    cutExact = rewrite parentStemAsPrefix in Refl

||| Expose the operational return at its computed concrete word, with
||| an exact trace equality from index substitution on this one value.
||| The common tape is the literal R39 split of the R34 prefix.
public export
0 returnedNativeBA : (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
  [2,1] [(4, anchorComponent True), (5, anchorComponent False)] (canonicalDestination siblingReadySource siblingReturned) **
  appendTransitions siblingPrefix (releaseRouteTrace route) = canonicalWhole siblingReadySource siblingReturned)
returnedNativeBA = expose siblingReturned siblingReturnedWord
  where
    0 reindex : {word : List Nat} -> {end : SystemState Nat Bool (\key => Unit) Unit String} -> (0 same : word = [2,1]) ->
      (old : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        word [(4, anchorComponent True), (5, anchorComponent False)] end) ->
      (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [2,1] [(4, anchorComponent True), (5, anchorComponent False)] end **
        releaseRouteTrace route = releaseRouteTrace old)
    reindex Refl old = (old ** Refl)
    0 expose : (result : CanonicalReleaseReturn siblingReadySource) -> (0 same : canonicalWord siblingReadySource result = [2,1]) ->
      (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [2,1] [(4, anchorComponent True), (5, anchorComponent False)] (canonicalDestination siblingReadySource result) **
        appendTransitions siblingPrefix (releaseRouteTrace route) = canonicalWhole siblingReadySource result)
    expose (_ ** native) same = case reindex same (reorderedRoute (nativeReturn native)) of
      (route ** exact) => (route ** trans (cong (appendTransitions siblingPrefix) exact)
        (sym (cong (\common => appendTransitions common (releaseRouteTrace (reorderedRoute (nativeReturn native)))) parentStemAsPrefix)))
