module DGamma.L2R18PacketLifecycle

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R14ActionShapes
import DGamma.L2R18LifecycleShapes
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Shared payload is derived from the known dependency-free, empty-program
||| actor. False names Begin's output; True names the empty terminal output.
public export
quietPacketPayload : Bool -> Fiber Nat Bool (\key => Unit) Unit String
quietPacketPayload False = setFiberLifecycle (freshFiber (smallComponent False) Root)
  (Reloading [] id EmptyView)
quietPacketPayload True = setFiberLifecycle
  (setFiberLifecycle (freshFiber (smallComponent False) Root) (Reloading [] id EmptyView))
  (Active id EmptyView)

||| The quiet actor's clean inactive phase and empty view reduce on ANY
||| registry in which the source lookup identifies this fiber.
export
0 quietPacketBeginRaw : (source : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} 2 (registry source) = Just (freshFiber (smallComponent False) Root)) ->
  applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) source = Just (LBeginTag,
    MkSystemState (worldState source) (replaceBinding @{fst fixtureDictionaries} 2 (quietPacketPayload False) (registry source)))
quietPacketBeginRaw source found = nativeBeginRawAtFound (fst fixtureDictionaries) (snd fixtureDictionaries)
  2 source (freshFiber (smallComponent False) Root) EmptyView found Refl Refl
