module DGamma.L2R71PacketActorRead

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R71InactiveInsertFrame

%default total
%unbound_implicits off

||| Native Begin cannot find a missing owner. Follow its real source row
||| back through the previous native Child Insert to the packet's entry.
export
0 packetActorRead : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (packet : CoreNativePacket states) ->
  (actor : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry (states 0)) = Just actor)
packetActorRead states packet = observe (lookupFiber @{fst fixtureDictionaries}
  {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry (states 1))) Refl
  where
    0 observe : (seen : Maybe (Fiber Nat Bool (\_ => Unit) Unit String)) ->
      (0 read : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
        {error = String} {value = \_ => Unit} 2 (registry (states 1)) = seen) ->
      (actor : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
        {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry (states 0)) = Just actor)
    observe (Just row) read = case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5
      (\same => case same of Refl impossible) (ChildOf 2) (smallComponent False) (states 0) (states 1) row (insertEdge packet) of
      (_, stable, _) => (row ** trans (sym stable) read)
    observe Nothing read = case trans (sym absent) (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) (states 1) (states 2) LBeginTag (beginEdge packet)) of Refl impossible
      where
        0 absent : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
          {error = String} {value = \_ => Unit} (LBegin 2) (states 1) = Nothing
        absent = rewrite read in Refl
