module DGamma.L2R34Native

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Parent0's exact installed frame. Every completed identity callback still
||| contributes the real pushLocalUndo and confines its table as L-Iter does.
public export
siblingFrame : Nat -> Fiber Nat Bool (\key => Unit) Unit String
siblingFrame = frame
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber (siblingProgram [0,1,2]) Root
    spec : CoeffectSpec Bool
    spec = componentProvisions (siblingProgram [0,1,2])
    tableAfter : Nat -> OwnedTable Bool (\key => Unit) spec
    tableAfter Z = fiberTable base
    tableAfter (S done) = restrictOwnedPreservingOrder @{snd fixtureDictionaries} spec (ownedValues (tableAfter done))
    undoAfter : Nat -> LocalState Bool (\key => Unit) Unit spec -> LocalState Bool (\key => Unit) Unit spec
    undoAfter Z = id
    undoAfter (S done) = pushLocalUndo @{snd fixtureDictionaries} spec (undoAfter done) id
    frame : Nat -> Fiber Nat Bool (\key => Unit) Unit String
    frame 0 = setFiberLifecycle base (Reloading [registeredStep 0, registeredStep 1, registeredStep 2] id EmptyView)
    frame 1 = setFiberRuntime base (tableAfter 1) (Reloading [registeredStep 1, registeredStep 2] (undoAfter 1) EmptyView)
    frame 2 = setFiberRuntime base (tableAfter 2) (Reloading [registeredStep 2] (undoAfter 2) EmptyView)
    frame _ = setFiberRuntime base (tableAfter 3) (Active (undoAfter 3) EmptyView)

||| Operation-built states for the distinguished finite word. The two
||| siblings retire at cuts 8 and 9; the neutral third child is left alone.
public export
siblingState : Nat -> SystemState Nat Bool (\key => Unit) Unit String
siblingState = states
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber (siblingProgram [0,1,2]) Root
    a, b, c : Fiber Nat Bool (\key => Unit) Unit String
    a = freshFiber (anchorComponent True) (ChildOf 0)
    b = freshFiber (anchorComponent False) (ChildOf 0)
    c = freshFiber (siblingProgram []) (ChildOf 0)
    initial : SystemState Nat Bool (\key => Unit) Unit String
    initial = MkSystemState () emptyContext
    born : SystemState Nat Bool (\key => Unit) Unit String
    born = MkSystemState () (insertBinding @{fst fixtureDictionaries} 0 base (registry initial) Refl)
    advanceFrame : Nat -> SystemState Nat Bool (\key => Unit) Unit String -> SystemState Nat Bool (\key => Unit) Unit String
    advanceFrame pc before = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 0 (siblingFrame pc) (registry before))
    opened : SystemState Nat Bool (\key => Unit) Unit String
    opened = advanceFrame 0 born
    firstChild : SystemState Nat Bool (\key => Unit) Unit String
    firstChild = MkSystemState () (insertBinding @{fst fixtureDictionaries} 1 a (registry opened) Refl)
    firstIter : SystemState Nat Bool (\key => Unit) Unit String
    firstIter = advanceFrame 1 firstChild
    secondChild : SystemState Nat Bool (\key => Unit) Unit String
    secondChild = MkSystemState () (insertBinding @{fst fixtureDictionaries} 2 b (registry firstIter) Refl)
    secondIter : SystemState Nat Bool (\key => Unit) Unit String
    secondIter = advanceFrame 2 secondChild
    thirdChild : SystemState Nat Bool (\key => Unit) Unit String
    thirdChild = MkSystemState () (insertBinding @{fst fixtureDictionaries} 3 c (registry secondIter) Refl)
    finished : SystemState Nat Bool (\key => Unit) Unit String
    finished = advanceFrame 3 thirdChild
    retiredA : SystemState Nat Bool (\key => Unit) Unit String
    retiredA = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 1 (retireFiber a) (registry finished))
    retiredBoth : SystemState Nat Bool (\key => Unit) Unit String
    retiredBoth = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 2 (retireFiber b) (registry retiredA))
    removedA : SystemState Nat Bool (\key => Unit) Unit String
    removedA = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 1 (registry retiredBoth))
    removedBoth : SystemState Nat Bool (\key => Unit) Unit String
    removedBoth = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 2 (registry removedA))
    rootA : SystemState Nat Bool (\key => Unit) Unit String
    rootA = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4
      (freshFiber (anchorComponent True) Root) (registry removedBoth) Refl)
    rootB : SystemState Nat Bool (\key => Unit) Unit String
    rootB = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (anchorComponent False) Root) (registry rootA) Refl)
    states : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    states 0 = initial
    states 1 = born
    states 2 = opened
    states 3 = firstChild
    states 4 = firstIter
    states 5 = secondChild
    states 6 = secondIter
    states 7 = thirdChild
    states 8 = finished
    states 9 = retiredA
    states 10 = retiredBoth
    states 11 = removedA
    states 12 = removedBoth
    states 13 = rootA
    states _ = rootB

public export
siblingAction : Fin 10 -> Action Nat Bool (\key => Unit) Unit String
siblingAction 0 = OInsert 0 Root (siblingProgram [0,1,2])
siblingAction 1 = LBegin 0
siblingAction 2 = OInsert 1 (ChildOf 0) (anchorComponent True)
siblingAction 3 = LAdvance 0
siblingAction 4 = OInsert 2 (ChildOf 0) (anchorComponent False)
siblingAction 5 = LAdvance 0
siblingAction 6 = OInsert 3 (ChildOf 0) (siblingProgram [])
siblingAction 7 = LAdvance 0
siblingAction 8 = ORetire 1
siblingAction 9 = ORetire 2

public export
siblingRule : Fin 10 -> RuleTag
siblingRule 0 = OInsertTag
siblingRule 1 = LBeginTag
siblingRule 2 = OInsertTag
siblingRule 3 = LIterTag
siblingRule 4 = OInsertTag
siblingRule 5 = LIterTag
siblingRule 6 = OInsertTag
siblingRule 7 = LFinishTag
siblingRule 8 = ORetireTag
siblingRule 9 = ORetireTag

||| Each edge is checked by the real evaluator plus the registry monitor.
public export
0 siblingEdge : (slot : Fin 10) -> Transition (siblingState (finToNat slot)) (siblingState (S (finToNat slot)))
siblingEdge 0 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 0) (siblingRule 0) Refl
siblingEdge 1 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 1) (siblingRule 1) Refl
siblingEdge 2 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 2) (siblingRule 2) Refl
siblingEdge 3 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 3) (siblingRule 3) Refl
siblingEdge 4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 4) (siblingRule 4) Refl
siblingEdge 5 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 5) (siblingRule 5) Refl
siblingEdge 6 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 6) (siblingRule 6) Refl
siblingEdge 7 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 7) (siblingRule 7) Refl
siblingEdge 8 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 8) (siblingRule 8) Refl
siblingEdge 9 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (siblingAction 9) (siblingRule 9) Refl

||| This prefix starts literally empty and ends just after the two Retires.
public export
0 siblingPrefix : Transitions (siblingState 0) (siblingState 10)
siblingPrefix =
  (MoreTransitions (siblingEdge 0)
    (MoreTransitions (siblingEdge 1)
    (MoreTransitions (siblingEdge 2)
    (MoreTransitions (siblingEdge 3)
    (MoreTransitions (siblingEdge 4)
    (MoreTransitions (siblingEdge 5)
    (MoreTransitions (siblingEdge 6)
    (MoreTransitions (siblingEdge 7)
    (MoreTransitions (siblingEdge 8)
    (MoreTransitions (siblingEdge 9)
      NoTransitions))))))))))
