module DGamma.L2R94SlotInput

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| Evidence available at this source, forwarded only along original edges.
||| Name decisions here are the scanner's; the evaluator retains its own.
public export
data SlotInput : (scanName : DecEq Nat) -> Maybe PacketSlot -> SystemState Nat Bool (\_ => Unit) Unit String -> Type where
  BirthInput : {0 ne : DecEq Nat} -> {0 state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    SlotInput ne (Just ChildBirth) state
  BeginInput : {0 ne : DecEq Nat} -> {0 state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 child : Component Bool (\_ => Unit) Unit String} -> (0 empty : EmptyChildPayload child) ->
    (0 resident : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry state) = Just (freshFiber child (ChildOf 2))) -> SlotInput ne (Just OwnerBegin) state
  FinishInput : {0 ne : DecEq Nat} -> {0 state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 child : Component Bool (\_ => Unit) Unit String} -> (0 empty : EmptyChildPayload child) ->
    (0 resident : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry state) = Just (freshFiber child (ChildOf 2))) ->
    (0 opened : Fiber Nat Bool (\_ => Unit) Unit String) ->
    (0 owner : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      2 (registry state) = Just opened) -> SlotInput ne (Just OwnerFinish) state
  RetireInput : {0 ne : DecEq Nat} -> {0 state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 child : Component Bool (\_ => Unit) Unit String} -> (0 empty : EmptyChildPayload child) ->
    (0 resident : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry state) = Just (freshFiber child (ChildOf 2))) -> SlotInput ne (Just ChildRetire) state
  RemoveInput : {0 ne : DecEq Nat} -> {0 state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 child : Component Bool (\_ => Unit) Unit String} -> (0 empty : EmptyChildPayload child) ->
    (0 resident : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry state) = Just (retireFiber (freshFiber child (ChildOf 2)))) -> SlotInput ne (Just ChildRemove) state
  EndInput : {0 ne : DecEq Nat} -> {0 state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    SlotInput ne Nothing state
