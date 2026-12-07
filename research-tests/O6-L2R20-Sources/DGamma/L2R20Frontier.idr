module DGamma.L2R20Frontier

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect
import Decidable.Decidable
import Decidable.Equality.Core
import Prelude.EqOrd
import Prelude.Num

%default total
%unbound_implicits off

||| The predecessor and replacement observations refer to the SAME physical
||| cut. Neither observation substitutes a word for an indexed split.
export
0 nativePassageCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (nativeActionAt (transitionCount (passagePrefix passage)) old = Just (passageCrossed passage),
   nativeActionAt (transitionCount (passagePrefix passage)) new = Just (OInsert (passageRoot passage) Root (passageComponent passage)))
nativePassageCut passage =
  (atHead (passagePrefix passage) (passageOldCross passage)
    (MoreTransitions (passageOldRoot passage) (passageOldTail passage)) (passageOldSplit passage)
    (passageCrossed passage) (passageOldCrossAction passage),
   atHead (passagePrefix passage) (passageNewRoot passage)
    (MoreTransitions (passageNewCross passage) (passageNewTail passage)) (passageNewSplit passage)
    (OInsert (passageRoot passage) Root (passageComponent passage)) (passageNewRootAction passage))
  where
    0 atHead : {before, afterState, end : SystemState name key value world error} ->
      {global : Transitions initial end} ->
      (pre : Transitions initial before) -> (step : Transition before afterState) -> (rest : Transitions afterState end) ->
      (0 split : appendTransitions pre (MoreTransitions step rest) = global) ->
      (action : Action name key value world error) -> (0 label : transitionAction step = action) ->
      nativeActionAt (transitionCount pre) global = Just action
    atHead pre (Fired ne ke actual tag ok) rest split action label =
      trans (cong (nativeActionAt (transitionCount pre)) (sym split))
        (trans (cong (\slot => nativeActionAt slot (appendTransitions pre (MoreTransitions (Fired ne ke actual tag ok) rest)))
          (sym (plusZeroRightNeutral (transitionCount pre))))
          (trans (nativeActionAtAfterPrefix pre (MoreTransitions (Fired ne ke actual tag ok) rest) 0) (cong Just label)))

||| Root4's selected source birth is ordinal 6 on the actual advanced
||| frontier. Any native adjacent Root4 passage at that birth crosses the
||| actual Remove2 and puts its replacement birth at ordinal 5.
export
0 advancedRoot4Crossing : {newLast : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) newLast} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selectedRoot : passageRoot passage = 4) ->
  (0 selectedComponent : passageComponent passage = anchorComponent True) ->
  (passageCrossed passage = ORemove 2,
   nativeActionAt 5 new = Just (OInsert 4 Root (anchorComponent True)))
advancedRoot4Crossing {new} passage atSelectedBirth selectedRoot selectedComponent =
  (sym (justInjective (trans (sym observedOld) (fst (nativePassageCut passage)))),
   trans (trans (sym observedNew) (snd (nativePassageCut passage)))
     (cong Just (trans (cong (\root => OInsert root Root (passageComponent passage)) selectedRoot)
       (cong (OInsert 4 Root) selectedComponent))))
  where
    0 cut : transitionCount (passagePrefix passage) = 5
    cut = cong pred atSelectedBirth
    0 observedOld : nativeActionAt (transitionCount (passagePrefix passage)) (fst root5Advanced) = Just (ORemove 2)
    observedOld = trans (cong (\slot => nativeActionAt slot (fst root5Advanced)) cut) Refl
    0 observedNew : nativeActionAt (transitionCount (passagePrefix passage)) new = nativeActionAt 5 new
    observedNew = cong (\slot => nativeActionAt slot new) cut

||| Observe an indexed edge one step after a native prefix; the first edge
||| is retained at the genuine source and no state equality is inferred.
export
0 nativePassageNext : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, boundary, middle, afterState, end : SystemState name key value world error} ->
  {global : Transitions initial end} ->
  (pre : Transitions initial boundary) -> (firstEdge : Transition boundary middle) ->
  (edge : Transition middle afterState) -> (rest : Transitions afterState end) ->
  (0 split : appendTransitions pre (MoreTransitions firstEdge (MoreTransitions edge rest)) = global) ->
  nativeActionAt (S (transitionCount pre)) global = Just (transitionAction edge)
nativePassageNext pre firstEdge (Fired ne ke action tag ok) rest split =
  trans (cong (nativeActionAt (S (transitionCount pre))) (sym split))
    (trans (cong (\slot => nativeActionAt slot (appendTransitions pre (MoreTransitions firstEdge (MoreTransitions (Fired ne ke action tag ok) rest))))
      (trans (cong S (sym (plusZeroRightNeutral (transitionCount pre)))) (plusSuccRightSucc (transitionCount pre) 0)))
      (nativeActionAtAfterPrefix pre (MoreTransitions firstEdge (MoreTransitions (Fired ne ke action tag ok) rest)) 1))

||| The crossed Remove2 is necessarily displaced to global slot 6, the
||| second edge of the replacement pair. This refers to every indexed
||| adjacent passage of the selected root, not just one evaluator run.
export
0 advancedRoot4DisplacesRemove : {newLast : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) newLast} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selectedRoot : passageRoot passage = 4) ->
  (0 selectedComponent : passageComponent passage = anchorComponent True) ->
  nativeActionAt 6 new = Just (ORemove 2)
advancedRoot4DisplacesRemove {new} passage atSelectedBirth selectedRoot selectedComponent =
  trans (sym (cong (\slot => nativeActionAt slot new) atSelectedBirth))
    (trans (nativePassageNext (passagePrefix passage) (passageNewRoot passage)
      (passageNewCross passage) (passageNewTail passage) (passageNewSplit passage))
      (cong Just (trans (passageNewCrossAction passage)
        (fst (advancedRoot4Crossing passage atSelectedBirth selectedRoot selectedComponent)))))

||| Labels may be transported by a word equation; THIS observation says
||| nothing about the source states, endpoints, dictionaries or release keys.
export
0 nativeActionAtWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (slot : Nat) -> nativeActionAt slot trace = head' (drop slot (nativeActionWord trail))
nativeActionAtWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) Z = Refl
nativeActionAtWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) (S slot) = Refl
nativeActionAtWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag ok) rest later) Z = Refl
nativeActionAtWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag ok) rest later) (S slot) =
  nativeActionAtWord later slot

||| Native suffix labels are unchanged by a passage at EVERY corresponding
||| suffix slot. Only the proof of label equality uses the tail action word.
export
0 nativePassageSuffixSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  (passage : NativeRootPassage name key world error value old new) -> (slot : Nat) ->
  nativeActionAt (transitionCount (passagePrefix passage) + S (S slot)) old =
  nativeActionAt (transitionCount (passagePrefix passage) + S (S slot)) new
nativePassageSuffixSlots passage slot =
  trans (cong (nativeActionAt position) (sym (passageOldSplit passage)))
    (trans (nativeActionAtAfterPrefix (passagePrefix passage)
      (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage))) (S (S slot)))
      (trans (nativeActionAtWord (passageOldTailTrail passage) slot)
        (trans (cong (\word => head' (drop slot word)) (passageTailWord passage))
          (trans (sym (nativeActionAtWord (passageNewTailTrail passage) slot))
            (trans (sym (nativeActionAtAfterPrefix (passagePrefix passage)
              (MoreTransitions (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage))) (S (S slot))))
              (cong (nativeActionAt position) (passageNewSplit passage)))))))
  where
    position : Nat
    position = transitionCount (passagePrefix passage) + S (S slot)

||| The suffix stays in its T22 order, unlike the old hoisted example:
||| Root5 is at 7, while Retire3 remains at 8. This does not equate any
||| of their source states to the old trace's source states.
export
0 advancedRoot4KeepsTailSlots : {newLast : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) newLast} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (nativeActionAt 7 new = Just (OInsert 5 Root (anchorComponent False)),
   nativeActionAt 8 new = Just (ORetire 3))
advancedRoot4KeepsTailSlots {new} passage atSelectedBirth =
  (trans (sym (atFixedCut 0)) Refl,
   trans (sym (atFixedCut 1)) Refl)
  where
    0 atFixedCut : (slot : Nat) -> nativeActionAt (5 + S (S slot)) (fst root5Advanced) = nativeActionAt (5 + S (S slot)) new
    atFixedCut slot = replace {p = \cut => nativeActionAt (cut + S (S slot)) (fst root5Advanced) = nativeActionAt (cut + S (S slot)) new}
      (cong pred atSelectedBirth) (nativePassageSuffixSlots passage slot)
