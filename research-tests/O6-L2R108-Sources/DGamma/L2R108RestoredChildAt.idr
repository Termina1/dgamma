module DGamma.L2R108RestoredChildAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R108NativeDecisions
import DGamma.L2R108EarlyRoot
import DGamma.L2R108ChosenChildFrame

%default total
%unbound_implicits off

||| Native Child on the actual early Root target, linked to the old first edge.
public export
data RestoredChildAt : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (owner, child, root : name) -> (moving : Component key value world error) ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 a, z : SystemState name key value world error} ->
  (0 core : Transitions a z) -> (0 early : EarlyRoot ne ke root moving a) -> Type where
  RestoredOnEarly : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 owner, child, root : name} -> {0 moving : Component key value world error} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 a, b, z : SystemState name key value world error} ->
    {0 rest : Transitions b z} -> {0 early : EarlyRoot ne ke root moving a} ->
    (ins : Transition a b) -> (comp : Component key value world error) ->
    (0 oldLabel : transitionAction ins = OInsert child (ChildOf owner) comp) ->
    (next : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)}
      (OInsert child (ChildOf owner) comp) (earlyState early) = Just (OInsertTag, next)) ->
    (0 frame : ChosenChildFrame child root moving (freshFiber comp (ChildOf owner)) b next) ->
    (0 valid : registryWellFormed @{fst (nativeDecisions ins)} @{snd (nativeDecisions ins)} next = True) ->
    RestoredChildAt owner child root moving ne ke (MoreTransitions ins rest) early
