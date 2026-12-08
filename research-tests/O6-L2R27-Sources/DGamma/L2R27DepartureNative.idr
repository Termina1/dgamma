module DGamma.L2R27DepartureNative

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R23CandidateWord
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27License
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Branch at the actual A release, before the old B retirement. Place
||| Root4 at that cut. Retire B before recovery, retire parent0, then enter
||| its actual departure. B stays present through LLeave and is removed
||| before the native LUnload. No circular retry or alternate dependency.
public export
departureCut : Nat -> SystemState Nat Bool (\key => Unit) Unit String
departureCut = cuts
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber registeredParent Root
    norm : OwnedTable Bool (\key => Unit) (componentProvisions registeredParent) -> OwnedTable Bool (\key => Unit) (componentProvisions registeredParent)
    norm table = restrictOwnedPreservingOrder @{snd fixtureDictionaries}
      (componentProvisions registeredParent) (ownedValues table)
    once : LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent) ->
      LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent)
    once = pushLocalUndo @{snd fixtureDictionaries} (componentProvisions registeredParent) id id
    twice : LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent) ->
      LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent)
    twice = pushLocalUndo @{snd fixtureDictionaries} (componentProvisions registeredParent) once id
    ownerActive : Fiber Nat Bool (\key => Unit) Unit String
    ownerActive = setFiberRuntime base (norm (norm (fiberTable base))) (Active twice EmptyView)
    insertedA : Registry Nat Bool (\key => Unit) Unit String
    insertedA = insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root)
      (registry (registeredState 8)) Refl
    retiredB : Registry Nat Bool (\key => Unit) Unit String
    retiredB = replaceBinding @{fst fixtureDictionaries} 2 (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) insertedA
    retiredParent : Registry Nat Bool (\key => Unit) Unit String
    retiredParent = replaceBinding @{fst fixtureDictionaries} 0 (retireFiber ownerActive) retiredB
    unloading : Fiber Nat Bool (\key => Unit) Unit String
    unloading = setFiberLifecycle (retireFiber ownerActive) (Unloading twice EmptyView Nothing)
    started : Registry Nat Bool (\key => Unit) Unit String
    started = replaceBinding @{fst fixtureDictionaries} 0 unloading retiredParent
    removedB : Registry Nat Bool (\key => Unit) Unit String
    removedB = deleteBinding @{fst fixtureDictionaries} 2 started
    restored : LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent)
    restored = twice (MkLocalState () (norm (fiberTable unloading)))
    finalReg : Registry Nat Bool (\key => Unit) Unit String
    finalReg = replaceBinding @{fst fixtureDictionaries} 0 (setFiberRuntime unloading (localTable restored) (Inactive Nothing)) removedB
    cuts : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    cuts 0 = MkSystemState () insertedA
    cuts 1 = MkSystemState () retiredB
    cuts 2 = MkSystemState () retiredParent
    cuts 3 = MkSystemState () started
    cuts 4 = MkSystemState () removedB
    cuts _ = MkSystemState (localWorld restored) finalReg

||| Independently checked departure branch edge 0.
public export
0 departureEdge0 : Transition (registeredState 8) (departureCut 0)
departureEdge0 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag Refl

||| Independently checked departure branch edge 1.
public export
0 departureEdge1 : Transition (departureCut 0) (departureCut 1)
departureEdge1 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 2) ORetireTag Refl

||| Independently checked departure branch edge 2.
public export
0 departureEdge2 : Transition (departureCut 1) (departureCut 2)
departureEdge2 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 0) ORetireTag Refl

||| Independently checked departure branch edge 3.
public export
0 departureEdge3 : Transition (departureCut 2) (departureCut 3)
departureEdge3 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LLeave 0) LLeaveTag Refl

||| Independently checked departure branch edge 4.
public export
0 departureEdge4 : Transition (departureCut 3) (departureCut 4)
departureEdge4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag Refl

||| Independently checked departure branch edge 5.
public export
0 departureEdge5 : Transition (departureCut 4) (departureCut 5)
departureEdge5 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LUnload 0) LUnloadTag Refl
