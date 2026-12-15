module DGamma.L2R85RootDiffersFromChild

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72CheckedInsertedRow
import DGamma.L2R85CheckedInsertGuards

%default total
%unbound_implicits off

||| Child5 was still fresh immediately after the genuine restored Root.
||| If the names agreed the actual Root's installed row would forbid that.
export
0 rootDiffersFromChild :
  (old, restored : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage old restored first oldEnd newEnd) ->
  Not (passageRoot passage = 5)
rootDiffersFromChild old restored passage same = absurd
  (trans (sym (checkedInsertedRow (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passageRoot passage) Root (passageComponent passage) (old 0) (restored 0) (passageEarlyRoot passage)))
    (replace {p = \n => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool}
      {value = \_ => Unit} {world = Unit} {error = String} n (registry (restored 0)) = Nothing}
      (sym same) (fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries) 5
        (ChildOf 2) (smallComponent False) (restored 0) (restored 1) (insertEdge (passageNewPacket passage))))))
