module DGamma.L2R51RootProvisionObstruction

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionPremiseSplit
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R35LeafSuffix
import DGamma.L2R38Root45Cells

%default total
%unbound_implicits off

||| Repaired Definition 69 checks an actual acting fiber *after* its
||| edge. On the supplied Root5 Finish it is Active but its declared
||| False provision has no value: this fixture's program was empty.
export
0 noTotalAtRootFiveSplice : {0 initial, before, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions initial before) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] before end) ->
  (0 actual : Root45Cells end) ->
  Not (TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
noTotalAtRootFiveSplice past life actual evidence = impossibleValue
  (atTerminal (fst fixtureDictionaries) (snd fixtureDictionaries) 5 life
    (snd (totalAppendSplit past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life) evidence))
    (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView))
    (activeRoot5 actual) Refl False Here)
  where
    0 impossibleValue : False = True -> Void
    impossibleValue Refl impossible
    0 lastBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
      (ne : DecEq name) -> (ke : DecEq key) ->
      {0 start, middle, final : SystemState name key value world error} ->
      (opening : Transition start middle) -> (closing : Transition middle final) ->
      TraceComponentsTotal ne ke (MoreTransitions opening (MoreTransitions closing NoTransitions)) ->
      TransitionComponentTotal ne ke closing
    lastBoundary _ _ _ _ (TraceComponentsTotalStep _ _ _ (TraceComponentsTotalStep _ _ closingTotal TraceComponentsTotalEnd)) = closingTotal
    0 atTerminal : {name, key, world, error : Type} -> {value : key -> Type} ->
      (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
      {0 start, finish : SystemState name key value world error} ->
      (run : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start finish) ->
      TraceComponentsTotal ne ke (leafLifeTrace ne ke run) ->
      (fiber : Fiber name key value world error) ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry finish) = Just fiber ->
      isActive (fiberLifecycle fiber) = True -> ActiveFiberProvidesAll ke fiber
    atTerminal ne ke actor {start} {finish} (LeafLifeThen {opened} _ begins finishes LeafLifeDone) evidence =
      lastBoundary ne ke (Fired {before = start} {afterState = opened} ne ke (LBegin actor) LBeginTag begins)
        (Fired {before = opened} {afterState = finish} ne ke (LAdvance actor) LFinishTag finishes) evidence
