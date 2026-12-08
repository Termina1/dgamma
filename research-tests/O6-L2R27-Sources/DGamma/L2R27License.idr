module DGamma.L2R27License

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
import DGamma.L2R27Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual two program counters at the native child inserts. The second
||| is after the first callback's checked LIter, not a second catalog choice
||| at the first program counter.
export
0 registeredRequests :
  (ParentRegistrationYield registeredProtocol (fst fixtureDictionaries) 0 (anchorComponent True) (registeredState 2),
   ParentRegistrationYield registeredProtocol (fst fixtureDictionaries) 0 (anchorComponent False) (registeredState 4))
registeredRequests =
  (MkParentRegistrationYield first Refl (registeredStep 0) [registeredStep 1] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl,
   MkParentRegistrationYield second Refl (registeredStep 1) [] once EmptyView Refl (There Here) 0 1 Refl Refl 1 Refl Refl)
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber registeredParent Root
    first : Fiber Nat Bool (\key => Unit) Unit String
    first = setFiberLifecycle base (Reloading [registeredStep 0, registeredStep 1] id EmptyView)
    once : LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent) ->
      LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent)
    once = pushLocalUndo @{snd fixtureDictionaries} (componentProvisions registeredParent) id id
    second : Fiber Nat Bool (\key => Unit) Unit String
    second = setFiberRuntime base (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
      (componentProvisions registeredParent) (ownedValues (fiberTable base))) (Reloading [registeredStep 1] once EmptyView)
