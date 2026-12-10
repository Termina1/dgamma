module DGamma.L2R35OriginalLife

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Explicit applications of the expected lifecycle writes on the actual AB
||| endpoint. These states supply no native success until the single-step
||| checks below establish it for each transition and tag.
public export
siblingLifeCut : Fin 7 -> SystemState Nat Bool (\key => Unit) Unit String
siblingLifeCut selected = cuts selected
  where
    neutral, firstRoot, secondRoot : Fiber Nat Bool (\key => Unit) Unit String
    neutral = freshFiber (siblingProgram []) (ChildOf 0)
    firstRoot = freshFiber (anchorComponent True) Root
    secondRoot = freshFiber (anchorComponent False) Root
    writeFiber : Nat -> Fiber Nat Bool (\key => Unit) Unit String ->
      SystemState Nat Bool (\key => Unit) Unit String -> SystemState Nat Bool (\key => Unit) Unit String
    writeFiber actor seen current = MkSystemState () (replaceBinding @{fst fixtureDictionaries} actor seen (registry current))
    atBegin3, atFinish3, atBegin4, atFinish4, atBegin5, atFinish5 : SystemState Nat Bool (\key => Unit) Unit String
    atBegin3 = writeFiber 3 (setFiberLifecycle neutral (Reloading [] id EmptyView)) (siblingState 14)
    atFinish3 = writeFiber 3 (setFiberLifecycle neutral (Active id EmptyView)) atBegin3
    atBegin4 = writeFiber 4 (setFiberLifecycle firstRoot (Reloading [] id EmptyView)) atFinish3
    atFinish4 = writeFiber 4 (setFiberLifecycle firstRoot (Active id EmptyView)) atBegin4
    atBegin5 = writeFiber 5 (setFiberLifecycle secondRoot (Reloading [] id EmptyView)) atFinish4
    atFinish5 = writeFiber 5 (setFiberLifecycle secondRoot (Active id EmptyView)) atBegin5
    cuts : Fin 7 -> SystemState Nat Bool (\key => Unit) Unit String
    cuts 0 = siblingState 14
    cuts 1 = atBegin3
    cuts 2 = atFinish3
    cuts 3 = atBegin4
    cuts 4 = atFinish4
    cuts 5 = atBegin5
    cuts 6 = atFinish5
