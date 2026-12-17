module DGamma.CP5L3R44NoCheckedRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10LocatedHasEdge
import DGamma.CP5L3R30CheckedEdgeMember
import DGamma.CP5L3R43RetireAtStamp
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Refute any portable Retire packet against a checked word with no raw
||| ORetire member. This inspects the packet's original native occurrence.
public export
0 l3r44NoCheckedRetire :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {initial, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions initial finalState} -> {stamp : RegistrationGeneration Nat} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R7CheckedWord nameEq keyEq ops tape ->
  ((actor : Nat) -> Not (Elem (ORetire actor) ops)) ->
  Not (L3R43RetireAtStamp nameEq tape stamp)
l3r44NoCheckedRetire {ops} checked absent packet = absent (retireActor packet)
  (replace {p = \op => Elem op ops} (locatedAction (retireOccurrence packet))
    (l3r30CheckedEdgeMember checked (l3r10LocatedHasEdge (retireOccurrence packet))))
