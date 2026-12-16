module DGamma.L2R24AdmittedCuts

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5CurrentCut
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R11WordInventory
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R20Frontier
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R22Admitted
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Project the exact full words of one genuinely checked native motion,
||| without observing proof/dictionary identity in its tails.
export
0 literalPassageWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (motion : NativeRootPassage name key world error value old new) ->
  (nativeActionWord oldTrail = replayActionWord (passagePrefix motion) ++ passageCrossed motion ::
      OInsert (passageRoot motion) Root (passageComponent motion) :: replayActionWord (passageOldTail motion),
   nativeActionWord newTrail = replayActionWord (passagePrefix motion) ++ OInsert (passageRoot motion) Root (passageComponent motion) ::
      passageCrossed motion :: replayActionWord (passageOldTail motion))
literalPassageWords oldTrail newTrail motion =
  (trans (wordFromNativeSplit oldTrail (passagePrefix motion) (passageOldCross motion) (passageOldRoot motion)
      (passageOldTail motion) (passageOldSplit motion)) (cong (replayActionWord (passagePrefix motion) ++)
      (cong2 (::) (passageOldCrossAction motion) (cong2 (::) (passageOldRootAction motion) Refl))),
   trans (wordFromNativeSplit newTrail (passagePrefix motion) (passageNewRoot motion) (passageNewCross motion)
      (passageNewTail motion) (passageNewSplit motion)) (cong (replayActionWord (passagePrefix motion) ++)
      (cong2 (::) (passageNewRootAction motion) (cong2 (::) (passageNewCrossAction motion)
        (trans (sym (trailObservesIndexedWord (passageNewTailTrail motion)))
          (trans (sym (passageTailWord motion)) (trailObservesIndexedWord (passageOldTailTrail motion))))))))

||| A differing Retire / root-insert at the same physical ordinal must be
||| the first changed slot of a word swap with a root as its old second
||| edge. An unchanged prefix or suffix cannot produce this pair.
export
0 selectRetireSwapAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (pre, post : List (Action name key value world error)) ->
  (cross : Action name key value world error) -> (moving, root, child : name) ->
  (movingComp, component : Component key value world error) -> (slot : Nat) ->
  (0 before : head' (drop slot (pre ++ cross :: OInsert moving Root movingComp :: post)) = Just (ORetire child)) ->
  (0 afterHere : head' (drop slot (pre ++ OInsert moving Root movingComp :: cross :: post)) = Just (OInsert root Root component)) ->
  (length pre = slot, cross = ORetire child, OInsert moving Root movingComp = OInsert root Root component)
selectRetireSwapAt [] post cross moving root child movingComp component Z before afterHere =
  (Refl, justInjective before, justInjective afterHere)
selectRetireSwapAt [] post cross moving root child movingComp component (S Z) before afterHere =
  case justInjective before of Refl impossible
selectRetireSwapAt [] post cross moving root child movingComp component (S (S later)) before afterHere =
  case justInjective (trans (sym before) afterHere) of Refl impossible
selectRetireSwapAt (_ :: rest) post cross moving root child movingComp component Z before afterHere =
  case justInjective (trans (sym before) afterHere) of Refl impossible
selectRetireSwapAt (_ :: rest) post cross moving root child movingComp component (S slot) before afterHere =
  case selectRetireSwapAt rest post cross moving root child movingComp component slot before afterHere of
    (cut, crossed, born) => (cong S cut, crossed, born)

||| Admit one motion using both genuinely observed cuts and both native
||| root-insert guards. The source child lookup/parent are supplied by the
||| actual source Retire, not inferred from a target shape or word swap.
export
0 admitObservedRetireMotion : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root, owner : name) -> (comp : Component key value world error) ->
  {initial, cut, oldCut, newCut, oldBorn, newBorn, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions initial oldEnd} -> {new : Transitions initial newEnd} ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (motion : NativeRootPassage name key world error value old new) ->
  (pre : Transitions initial cut) -> (reachedPre : Transitions initial newCut) ->
  (crossed : ForeignRetire name key world error value ne ke root owner cut oldCut) ->
  (0 late : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn)) ->
  (0 early : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) newCut = Just (OInsertTag, newBorn)) ->
  (oldPost : Transitions oldBorn oldEnd) -> (newPost : Transitions newBorn newEnd) ->
  (0 oldSplit : appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
    (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag late) oldPost)) = old) ->
  (0 newSplit : appendTransitions reachedPre (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag early) newPost) = new) ->
  (0 sameSlot : transitionCount reachedPre = transitionCount pre) ->
  (0 forced : ForcedOnTrace ne ke oldTrail (S (transitionCount pre))) ->
  (remaining : Nat) -> (0 beforeLaw : totalDistance ne ke oldTrail = S remaining) ->
  (0 afterLaw : totalDistance ne ke newTrail = remaining) ->
  (0 endpoint : RegistryExtensional name key world error value ne oldEnd newEnd) ->
  AdmittedDistanceMove name key world error value ne ke oldTrail newTrail
admitObservedRetireMotion {name} {key} {world} {error} {value} ne ke root owner comp
  {initial} {cut} {oldCut} {newCut} {oldBorn} {newBorn} {oldEnd} {newEnd} {old} {new}
  oldTrail newTrail motion pre reachedPre crossed late early oldPost newPost oldSplit newSplit sameSlot forced remaining beforeLaw afterLaw endpoint =
  case selectRetireSwapAt frontWord tailWord (passageCrossed motion) (passageRoot motion) root (retiredChild crossed)
    (passageComponent motion) comp (transitionCount pre) oldSeen newSeen of
    (width, crossedLabel, rootLabel) =>
      MkAdmittedDistanceMove root comp frontWord (ORetire (retiredChild crossed)) tailWord oldOcc newOcc
        (sym width) (trans sameSlot (sym width))
        (CrossChildRetire {parent = owner} (retiredPayload crossed) (retireFound crossed) (retireParent crossed) (retireForeign crossed))
        (replace {p = \n => ForcedOnTrace ne ke oldTrail (S n)} (sym width) forced)
        (trans (fst readWords) (cong (frontWord ++) (cong2 (::) crossedLabel (cong2 (::) rootLabel Refl))))
        (trans (snd readWords) (cong (frontWord ++) (cong2 (::) rootLabel (cong2 (::) crossedLabel Refl))))
        (checkedRootCurrentAvailable ne ke root comp oldCut oldBorn OInsertTag late)
        (checkedRootCurrentAvailable ne ke root comp newCut newBorn OInsertTag early)
        (S remaining) remaining beforeLaw afterLaw Refl endpoint
  where
    0 frontWord : List (Action name key value world error)
    frontWord = replayActionWord (passagePrefix motion)
    0 tailWord : List (Action name key value world error)
    tailWord = replayActionWord (passageOldTail motion)
    0 oldOcc : LocatedActionOccurrence (ORetire (retiredChild crossed)) old
    oldOcc = MkLocatedActionOccurrence cut oldCut pre (foreignRetireEdge crossed)
      (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag late) oldPost) Refl oldSplit
    0 newOcc : LocatedActionOccurrence (OInsert root Root comp) new
    newOcc = MkLocatedActionOccurrence newCut newBorn reachedPre (Fired ne ke (OInsert root Root comp) OInsertTag early)
      newPost Refl newSplit
    0 readWords : (nativeActionWord oldTrail = frontWord ++ passageCrossed motion ::
      OInsert (passageRoot motion) Root (passageComponent motion) :: tailWord,
      nativeActionWord newTrail = frontWord ++ OInsert (passageRoot motion) Root (passageComponent motion) ::
      passageCrossed motion :: tailWord)
    readWords = literalPassageWords oldTrail newTrail motion
    0 cutLabel : {ending : SystemState name key value world error} -> {whole : Transitions initial ending} ->
      (action : Action name key value world error) -> (loc : LocatedActionOccurrence action whole) ->
      nativeActionAt (locatedActionOrdinal loc) whole = Just action
    cutLabel action (MkLocatedActionOccurrence source target prior (Fired wn wk actual tag checked) post label split) =
      trans (cong (nativeActionAt (transitionCount prior)) (sym split))
        (trans (cong (\pos => nativeActionAt pos (appendTransitions prior (MoreTransitions (Fired wn wk actual tag checked) post)))
            (sym (plusZeroRightNeutral (transitionCount prior))))
          (trans (nativeActionAtAfterPrefix prior (MoreTransitions (Fired wn wk actual tag checked) post) 0) (cong Just label)))
    0 oldSeen : head' (drop (transitionCount pre) (frontWord ++ passageCrossed motion ::
      OInsert (passageRoot motion) Root (passageComponent motion) :: tailWord)) = Just (ORetire (retiredChild crossed))
    oldSeen = trans (cong (\word => head' (drop (transitionCount pre) word)) (sym (fst readWords)))
      (trans (sym (nativeActionAtWord oldTrail (transitionCount pre))) (cutLabel (ORetire (retiredChild crossed)) oldOcc))
    0 newSeen : head' (drop (transitionCount pre) (frontWord ++ OInsert (passageRoot motion) Root (passageComponent motion) ::
      passageCrossed motion :: tailWord)) = Just (OInsert root Root comp)
    newSeen = trans (cong (\word => head' (drop (transitionCount pre) word)) (sym (snd readWords)))
      (trans (sym (nativeActionAtWord newTrail (transitionCount pre)))
        (trans (cong (\n => nativeActionAt n new) (sym sameSlot)) (cutLabel (OInsert root Root comp) newOcc)))
