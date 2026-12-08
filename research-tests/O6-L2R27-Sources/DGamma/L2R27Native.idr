module DGamma.L2R27Native

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Snapshots constructed from registry operations, starting literally empty.
||| No target is cast from an evaluator. The two executed callbacks retain
||| their sequential accumulators and the closed view they began with.
public export
registeredState : Nat -> SystemState Nat Bool (\key => Unit) Unit String
registeredState = states
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber registeredParent Root
    childA : Fiber Nat Bool (\key => Unit) Unit String
    childA = freshFiber (anchorComponent True) (ChildOf 0)
    childB : Fiber Nat Bool (\key => Unit) Unit String
    childB = freshFiber (anchorComponent False) (ChildOf 0)
    initial : SystemState Nat Bool (\key => Unit) Unit String
    initial = MkSystemState () emptyContext
    born : SystemState Nat Bool (\key => Unit) Unit String
    born = MkSystemState () (insertBinding @{fst fixtureDictionaries} 0 base (registry initial) Refl)
    opened : SystemState Nat Bool (\key => Unit) Unit String
    opened = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 0
      (setFiberLifecycle base (Reloading [registeredStep 0, registeredStep 1] id EmptyView)) (registry born))
    firstChild : SystemState Nat Bool (\key => Unit) Unit String
    firstChild = MkSystemState () (insertBinding @{fst fixtureDictionaries} 1 childA (registry opened) Refl)
    cleanTable : OwnedTable Bool (\key => Unit) (componentProvisions registeredParent)
    cleanTable = restrictOwnedPreservingOrder @{snd fixtureDictionaries}
      (componentProvisions registeredParent) (ownedValues (fiberTable base))
    once : LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent) ->
      LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent)
    once = pushLocalUndo @{snd fixtureDictionaries} (componentProvisions registeredParent) id id
    iterated : SystemState Nat Bool (\key => Unit) Unit String
    iterated = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 0
      (setFiberRuntime base cleanTable (Reloading [registeredStep 1] once EmptyView)) (registry firstChild))
    secondChild : SystemState Nat Bool (\key => Unit) Unit String
    secondChild = MkSystemState () (insertBinding @{fst fixtureDictionaries} 2 childB (registry iterated) Refl)
    finished : SystemState Nat Bool (\key => Unit) Unit String
    finished = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 0
      (setFiberRuntime base (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
        (componentProvisions registeredParent) (ownedValues cleanTable))
        (Active (pushLocalUndo @{snd fixtureDictionaries} (componentProvisions registeredParent) once id) EmptyView)) (registry secondChild))
    retiredA : SystemState Nat Bool (\key => Unit) Unit String
    retiredA = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 1 (retireFiber childA) (registry finished))
    removedA : SystemState Nat Bool (\key => Unit) Unit String
    removedA = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 1 (registry retiredA))
    retiredB : SystemState Nat Bool (\key => Unit) Unit String
    retiredB = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 2 (retireFiber childB) (registry removedA))
    removedB : SystemState Nat Bool (\key => Unit) Unit String
    removedB = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 2 (registry retiredB))
    rootA : SystemState Nat Bool (\key => Unit) Unit String
    rootA = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4
      (freshFiber (anchorComponent True) Root) (registry removedB) Refl)
    rootB : SystemState Nat Bool (\key => Unit) Unit String
    rootB = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (anchorComponent False) Root) (registry rootA) Refl)
    states : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    states 0 = initial
    states 1 = born
    states 2 = opened
    states 3 = firstChild
    states 4 = iterated
    states 5 = secondChild
    states 6 = finished
    states 7 = retiredA
    states 8 = removedA
    states 9 = retiredB
    states 10 = removedB
    states 11 = rootA
    states _ = rootB

||| Physical input labels.
public export
registeredAction : Fin 12 -> Action Nat Bool (\key => Unit) Unit String
registeredAction 0 = OInsert 0 Root registeredParent
registeredAction 1 = LBegin 0
registeredAction 2 = OInsert 1 (ChildOf 0) (anchorComponent True)
registeredAction 3 = LAdvance 0
registeredAction 4 = OInsert 2 (ChildOf 0) (anchorComponent False)
registeredAction 5 = LAdvance 0
registeredAction 6 = ORetire 1
registeredAction 7 = ORemove 1
registeredAction 8 = ORetire 2
registeredAction 9 = ORemove 2
registeredAction 10 = OInsert 4 Root (anchorComponent True)
registeredAction 11 = OInsert 5 Root (anchorComponent False)

||| Enabled rule tags (especially the real LIter and LFinish).
public export
registeredRule : Fin 12 -> RuleTag
registeredRule 0 = OInsertTag
registeredRule 1 = LBeginTag
registeredRule 2 = OInsertTag
registeredRule 3 = LIterTag
registeredRule 4 = OInsertTag
registeredRule 5 = LFinishTag
registeredRule 6 = ORetireTag
registeredRule 7 = ORemoveTag
registeredRule 8 = ORetireTag
registeredRule 9 = ORemoveTag
registeredRule 10 = OInsertTag
registeredRule 11 = OInsertTag

||| Each branch independently checks the actual evaluator and monitor.
public export
0 registeredEdge : (slot : Fin 12) -> Transition (registeredState (finToNat slot)) (registeredState (S (finToNat slot)))
registeredEdge 0 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 0) (registeredRule 0) Refl
registeredEdge 1 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 1) (registeredRule 1) Refl
registeredEdge 2 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 2) (registeredRule 2) Refl
registeredEdge 3 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 3) (registeredRule 3) Refl
registeredEdge 4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 4) (registeredRule 4) Refl
registeredEdge 5 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 5) (registeredRule 5) Refl
registeredEdge 6 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 6) (registeredRule 6) Refl
registeredEdge 7 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 7) (registeredRule 7) Refl
registeredEdge 8 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 8) (registeredRule 8) Refl
registeredEdge 9 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 9) (registeredRule 9) Refl
registeredEdge 10 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 10) (registeredRule 10) Refl
registeredEdge 11 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 11) (registeredRule 11) Refl

||| Constructor-by-constructor checked run, not an execute-and-cast reifier.
public export
0 registeredRun : Transitions (registeredState 0) (registeredState 12)
registeredRun =
  MoreTransitions (registeredEdge 0)
    (MoreTransitions (registeredEdge 1)
      (MoreTransitions (registeredEdge 2)
        (MoreTransitions (registeredEdge 3)
          (MoreTransitions (registeredEdge 4)
            (MoreTransitions (registeredEdge 5)
              (MoreTransitions (registeredEdge 6)
                (MoreTransitions (registeredEdge 7)
                  (MoreTransitions (registeredEdge 8)
                    (MoreTransitions (registeredEdge 9)
                      (MoreTransitions (registeredEdge 10)
                        (MoreTransitions (registeredEdge 11)
                          NoTransitions)))))))))))
