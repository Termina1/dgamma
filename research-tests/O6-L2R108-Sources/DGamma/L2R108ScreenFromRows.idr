module DGamma.L2R108ScreenFromRows

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93ProductionScreenFacts
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenCell
import DGamma.L2R108OriginalCells
import DGamma.L2R108PacketRows

%default total
%unbound_implicits off

||| Use the literal labels of these exact cells and the two real source
||| child observations to supply CP3's per-edge internal classification.
export
0 screenFromRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (moving : Component key value world error) -> {owner, child : name} ->
  {0 a, z : SystemState name key value world error} -> {0 core : Transitions a z} ->
  (0 cells : OriginalCells owner child core) -> (0 rows : PacketRows ne ke moving owner child core) ->
  ProductionScreenFacts ne ke moving core
screenFromRows {name} {key} {world} {error} {value} ne ke moving {owner} {child}
    (FiveCells a b c d e z ins begin finish retire remove born began finished retired removed) rows =
  assemble {a1 = a} {b1 = b} {c1 = c} {d1 = d} {e1 = e} {z1 = z} {i = ins} {j = begin} {k = finish} {l = retire} {m = remove} rows
    (birthInternal a (actionForm born)) (beginInternal b (actionForm began)) (finishInternal c (actionForm finished))
    (\actual, found => retireInternal d (actionForm retired) actual found)
    (\actual, found => removeInternal e (actionForm removed) actual found)
  where
    0 assemble : {0 a1, b1, c1, d1, e1, z1 : SystemState name key value world error} ->
      {0 i : Transition a1 b1} -> {0 j : Transition b1 c1} -> {0 k : Transition c1 d1} ->
      {0 l : Transition d1 e1} -> {0 m : Transition e1 z1} ->
      (0 rowsAt : PacketRows ne ke moving owner child (MoreTransitions i (MoreTransitions j (MoreTransitions k
        (MoreTransitions l (MoreTransitions m NoTransitions)))))) ->
      (0 nonRootI : rootInputAtSource name key world error value ne (transitionAction i) a1 = False) ->
      (0 nonRootJ : rootInputAtSource name key world error value ne (transitionAction j) b1 = False) ->
      (0 nonRootK : rootInputAtSource name key world error value ne (transitionAction k) c1 = False) ->
      (0 nonRootL : (actual : Component key value world error) ->
        (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} child (registry d1) = Just (freshFiber actual (ChildOf owner))) ->
        rootInputAtSource name key world error value ne (transitionAction l) d1 = False) ->
      (0 nonRootM : (actual : Component key value world error) ->
        (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} child (registry e1) = Just (retireFiber (freshFiber actual (ChildOf owner)))) ->
        rootInputAtSource name key world error value ne (transitionAction m) e1 = False) ->
      ProductionScreenFacts ne ke moving (MoreTransitions i (MoreTransitions j (MoreTransitions k
        (MoreTransitions l (MoreTransitions m NoTransitions)))))
    assemble {i} {j} {k} {l} {m} (SeenRows {comp} atA atB atC atD atE atZ childD childE _ _) nI nJ nK nL nM =
      ScreenStep {edge = i} atA nI (ScreenStep {edge = j} atB nJ (ScreenStep {edge = k} atC nK
        (ScreenStep {edge = l} atD (nL comp childD) (ScreenStep {edge = m} atE (nM comp childE) (ScreenEnd atZ)))))

    0 birthInternal : {0 op : Action name key value world error} -> (state : SystemState name key value world error) ->
      ChosenAction owner child ChildBirth op -> rootInputAtSource name key world error value ne op state = False
    birthInternal state (ChosenBirth {comp = payload}) = Refl
    0 beginInternal : {0 op : Action name key value world error} -> (state : SystemState name key value world error) ->
      ChosenAction owner child OwnerBegin op -> rootInputAtSource name key world error value ne op state = False
    beginInternal state ChosenBegin = Refl
    0 finishInternal : {0 op : Action name key value world error} -> (state : SystemState name key value world error) ->
      ChosenAction owner child OwnerFinish op -> rootInputAtSource name key world error value ne op state = False
    finishInternal state ChosenFinish = Refl
    0 retireInternal : {0 op : Action name key value world error} -> (state : SystemState name key value world error) ->
      ChosenAction owner child ChildRetire op -> (comp : Component key value world error) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} child (registry state) = Just (freshFiber comp (ChildOf owner))) ->
      rootInputAtSource name key world error value ne op state = False
    retireInternal state ChosenRetire comp found = rewrite found in Refl
    0 removeInternal : {0 op : Action name key value world error} -> (state : SystemState name key value world error) ->
      ChosenAction owner child ChildRemove op -> (comp : Component key value world error) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} child (registry state) = Just (retireFiber (freshFiber comp (ChildOf owner)))) ->
      rootInputAtSource name key world error value ne op state = False
    removeInternal state ChosenRemove comp found = rewrite found in Refl
