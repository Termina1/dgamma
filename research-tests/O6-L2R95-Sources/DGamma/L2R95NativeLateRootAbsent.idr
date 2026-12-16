module DGamma.L2R95NativeLateRootAbsent

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R72CheckedInsertTag
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R93PacketEdgeDictionaries

%default total
%unbound_implicits off

||| Read name absence from the actual late Root; only the action is
||| aligned with its located label. The edge keeps its own decisions.
export
0 nativeLateRootAbsent : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) -> (edge : Transition a b) ->
  (0 label : transitionAction edge = OInsert root Root comp) ->
  lookupFiber @{fst (packetEdgeDictionaries edge)} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry a) = Nothing
nativeLateRootAbsent {a} {b} root comp (Fired ne ke op tag actual) label =
  fst (checkedInsertGuards ne ke root Root comp a b
    (replace {p = \rule => checkedApplyAction @{ne} @{ke} (OInsert root Root comp) a = Just (rule, b)}
      (checkedInsertTag ne ke root Root comp a b tag aligned) aligned))
  where
    0 aligned : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) a = Just (tag, b)
    aligned = replace {p = \act => checkedApplyAction @{ne} @{ke} act a = Just (tag, b)} label actual
