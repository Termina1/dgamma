module DGamma.L2R108OriginalCheckedCells

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R108NativeDecisions
import DGamma.L2R108EmptyPayload

%default total
%unbound_implicits off

||| Native transitions at the five typed boundaries, with their own choices
||| of evaluator and the same original empty component at the birth.
public export
data OriginalCheckedCells : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (owner, child : name) -> {0 a, z : SystemState name key value world error} -> Transitions a z -> Type where
  FiveChecked : {name, key, world, error : Type} -> {value : key -> Type} -> {0 owner, child : name} ->
    (a, b, c, d, e, z : SystemState name key value world error) ->
    (ins : Transition a b) -> (begin : Transition b c) -> (finish : Transition c d) ->
    (retire : Transition d e) -> (remove : Transition e z) ->
    (comp : Component key value world error) -> (0 empty : EmptyPayload comp) ->
    (0 birthLabel : transitionAction ins = OInsert child (ChildOf owner) comp) ->
    (0 insertRan : checkedApplyAction @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)}
      (OInsert child (ChildOf owner) comp) a = Just (OInsertTag, b)) ->
    (0 beginRan : checkedApplyAction @{fst (nativeDecisions begin)} @{snd (nativeDecisions begin)}
      (LBegin owner) b = Just (LBeginTag, c)) ->
    (0 finishRan : checkedApplyAction @{fst (nativeDecisions finish)} @{snd (nativeDecisions finish)}
      (LAdvance owner) c = Just (LFinishTag, d)) ->
    (0 retireRan : checkedApplyAction @{fst (nativeDecisions retire)} @{snd (nativeDecisions retire)}
      (ORetire child) d = Just (ORetireTag, e)) ->
    (0 removeRan : checkedApplyAction @{fst (nativeDecisions remove)} @{snd (nativeDecisions remove)}
      (ORemove child) e = Just (ORemoveTag, z)) ->
    OriginalCheckedCells owner child (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish
      (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
