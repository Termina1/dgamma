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
