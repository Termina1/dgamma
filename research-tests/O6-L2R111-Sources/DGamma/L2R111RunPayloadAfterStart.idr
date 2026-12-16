module DGamma.L2R111RunPayloadAfterStart

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R86RootOverlay
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108EmptyPayload
import DGamma.L2R108LateRootGuards
import DGamma.L2R108ForeignLookupObserved
import DGamma.L2R108OwnerChildDistinct
import DGamma.L2R108PacketCutGuards
import DGamma.L2R108EarlyRoot
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108RestoredChildAt
import DGamma.L2R108RelocationStart
import DGamma.L2R108RunOwnerControls
import DGamma.L2R108RunLifecycleTail
import DGamma.L2R108ChosenRootFrame
import DGamma.L2R108OldRequestWord
import DGamma.L2R108PackSixReached
import DGamma.L2R108ReachedCore
import DGamma.L2R111SameInsertedPayload
import DGamma.L2R111PayloadCore

%default total
%unbound_implicits off

||| Continue the one actual R108 start with its genuine trials. Seal the old
||| occurrence and the transported empty payload while constructing the moved
||| tape from those trials, before exposing the ordinary core projections.
export
runPayloadAfterStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, oldLast, late : SystemState name key value world error} -> {0 core : Transitions a oldLast} -> {0 ordinal : Nat} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (edge : Transition oldLast late) -> (0 label : transitionAction edge = OInsert root Root moving) ->
  (cut : PhysicalCut core ordinal) -> {0 prior : DGamma.CP3.AvailabilityTrace name key world error value core} ->
  RelocationStart (fst (nativeDecisions edge)) (snd (nativeDecisions edge)) owner child root moving cut prior ->
  PayloadCore owner child root moving edge cut prior
runPayloadAfterStart {name} {key} {world} {error} {value} {oldLast} {late} {owner} {child} {root} {moving} edge label cut {prior} started =
  consume (originalChecks started) (childAtRoot started) Refl
  where
    0 compareLate : {0 p, q : SystemState name key value world error} ->
      (oldRoot : Transition p q) -> (0 oldLabel : transitionAction oldRoot = OInsert root Root moving) ->
      (end : SystemState name key value world error) -> (0 frame : ChosenRootFrame root moving p end) ->
      runtimeSnapshot end = runtimeSnapshot q
    compareLate {p} {q} (Fired ne ke _ tag checked) oldLabel end frame =
      trans (reachedWithRoot frame) (trans (sym (cong (rootOverlay root moving) (originalWithoutChild frame)))
        (sym (rootInsertSnapshot ne ke root moving p q tag
          (replace {p = \op => checkedApplyAction @{ne} @{ke} op p = Just (tag, q)} oldLabel checked))))

    onChild : {0 b : SystemState name key value world error} ->
      {0 ins : Transition (cutState cut) b} -> {0 rest : Transitions b oldLast} ->
      RestoredChildAt owner child root moving (fst (nativeDecisions edge)) (snd (nativeDecisions edge))
        (MoreTransitions ins rest) (earlyRoot started) ->
      (next : (selected : Component key value world error) -> (reached : SystemState name key value world error) ->
        (0 oldLabel : transitionAction ins = OInsert child (ChildOf owner) selected) ->
        (0 ran : checkedApplyAction @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)}
          (OInsert child (ChildOf owner) selected) (earlyState (earlyRoot started)) = Just (OInsertTag, reached)) ->
        (0 frame : ChosenChildFrame child root moving (freshFiber selected (ChildOf owner)) b reached) ->
        (0 valid : registryWellFormed @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)} reached = True) ->
        PayloadCore owner child root moving edge cut prior) -> PayloadCore owner child root moving edge cut prior
    onChild (RestoredOnEarly _ selected oldLabel reached ran frame valid) next = next selected reached oldLabel ran frame valid

    consume : {0 literal : Transitions (cutState cut) oldLast} ->
      OriginalCheckedCells owner child literal ->
      RestoredChildAt owner child root moving (fst (nativeDecisions edge)) (snd (nativeDecisions edge)) literal (earlyRoot started) ->
      (0 split : literal = cutSuffix cut) -> PayloadCore owner child root moving edge cut prior
    consume (FiveChecked _ born oldOpen oldFinish oldRetire _ ins begin finish retire remove comp empty originalLabel
        insertOld beginOld finishOld retireOld removeOld) restored split =
      onChild {ins} {rest = MoreTransitions begin (MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions)))}
        restored replay
      where
        0 notOwner : Not (root = owner)
        notOwner = rootNotOwner (guards started)
        0 notChild : Not (root = child)
        notChild = rootNotChild (guards started)

        0 absentAtOpen : lookupFiber @{fst (nativeDecisions finish)} {name} {key} {world} {error} {value}
          root (registry oldOpen) = Nothing
        absentAtOpen =
          trans (sym (foreignLookupObserved (fst (nativeDecisions finish)) (fst (nativeDecisions finish))
            (snd (nativeDecisions finish)) root (LAdvance owner) LFinishTag oldOpen oldFinish notOwner finishOld))
            (trans (sym (foreignLookupObserved (fst (nativeDecisions retire)) (fst (nativeDecisions finish))
              (snd (nativeDecisions retire)) root (ORetire child) ORetireTag oldFinish oldRetire notChild retireOld))
              (trans (sym (foreignLookupObserved (fst (nativeDecisions remove)) (fst (nativeDecisions finish))
                (snd (nativeDecisions remove)) root (ORemove child) ORemoveTag oldRetire oldLast notChild removeOld))
                (trans (fixedRegistryLookupDecision (fst (nativeDecisions finish)) (fst (nativeDecisions edge)) root (registry oldLast))
                  (fst (lateRootGuards root moving edge label)))))

        0 atOriginalHead : (selected : Component key value world error) ->
          (0 oldLabel : transitionAction ins = OInsert child (ChildOf owner) selected) ->
          LocatedActionOccurrence (OInsert child (ChildOf owner) selected)
            (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
        atOriginalHead selected oldLabel = MkLocatedActionOccurrence (cutState cut) born NoTransitions ins
          (MoreTransitions begin (MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions)))) oldLabel Refl

        0 originalHeadZero : (selected : Component key value world error) ->
          (0 oldLabel : transitionAction ins = OInsert child (ChildOf owner) selected) ->
          locatedActionOrdinal (atOriginalHead selected oldLabel) = 0
        originalHeadZero selected oldLabel = Refl

        0 originalSite : (selected : Component key value world error) ->
          (0 oldLabel : transitionAction ins = OInsert child (ChildOf owner) selected) ->
          (site : LocatedActionOccurrence (OInsert child (ChildOf owner) selected) (cutSuffix cut) ** locatedActionOrdinal site = 0)
        originalSite selected oldLabel = replace
          {p = \run => (site : LocatedActionOccurrence (OInsert child (ChildOf owner) selected) run ** locatedActionOrdinal site = 0)}
          split (atOriginalHead selected oldLabel ** originalHeadZero selected oldLabel)

        replay : (selected : Component key value world error) -> (reached : SystemState name key value world error) ->
          (0 oldLabel : transitionAction ins = OInsert child (ChildOf owner) selected) ->
          (0 ran : checkedApplyAction @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)}
            (OInsert child (ChildOf owner) selected) (earlyState (earlyRoot started)) = Just (OInsertTag, reached)) ->
          (0 frame : ChosenChildFrame child root moving (freshFiber selected (ChildOf owner)) born reached) ->
          (0 valid : registryWellFormed @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)} reached = True) ->
          PayloadCore owner child root moving edge cut prior
        replay selected reached oldLabel ran frame valid =
          case runOwnerControls (fst (nativeDecisions ins)) (snd (nativeDecisions ins))
              (fst (nativeDecisions begin)) (fst (nativeDecisions finish)) (snd (nativeDecisions begin)) (snd (nativeDecisions finish))
              owner child root moving selected born oldOpen oldFinish reached notOwner notChild
              (ownerChildDistinct (fst (nativeDecisions ins)) (snd (nativeDecisions ins)) owner child comp (cutState cut) born insertOld)
              beginOld finishOld absentAtOpen frame valid of
            (opened ** Element finished controls) => case runLifecycleTail (fst (nativeDecisions finish)) (snd (nativeDecisions finish))
                (fst (nativeDecisions retire)) (fst (nativeDecisions remove)) (snd (nativeDecisions retire)) (snd (nativeDecisions remove))
                owner child root moving selected oldFinish oldRetire oldLast finished retireOld removeOld (fst (snd (snd controls))) (snd (snd (snd controls))) of
              (retired ** Element removed tail) => case packSixReached (fst (nativeDecisions edge)) (fst (nativeDecisions ins))
                  (fst (nativeDecisions begin)) (fst (nativeDecisions finish)) (fst (nativeDecisions retire)) (fst (nativeDecisions remove))
                  (snd (nativeDecisions edge)) (snd (nativeDecisions ins)) (snd (nativeDecisions begin)) (snd (nativeDecisions finish))
                  (snd (nativeDecisions retire)) (snd (nativeDecisions remove)) owner child root moving selected
                  (cutState cut) (earlyState (earlyRoot started)) reached opened finished retired removed (earlyChecked (earlyRoot started))
                  ran (fst controls) (fst (snd controls)) (fst tail) (fst (snd tail)) of
                (tape ** Element trail word) => ReachedPayloadCore
                  (ReachedSixEdges started selected removed tape trail word
                    (compareLate edge label removed (fst (snd (snd tail)))))
                  (originalSite selected oldLabel)
                  (replace {p = EmptyPayload} (sameInsertedPayload ins child (ChildOf owner) comp selected originalLabel oldLabel) empty)
