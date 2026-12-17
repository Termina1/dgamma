module DGamma.L2R85RootDiffersFromOwner

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R85CheckedBeginOwner
import DGamma.L2R85CheckedForeignLookup
import DGamma.L2R85CheckedInsertGuards

%default total
%unbound_implicits off

||| Owner 2 was already present at the shared cut: its original Begin row
||| transports back across authentic Child5 insertion. No passageForeign use.
export
0 rootDiffersFromOwner :
  (old, restored : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage old restored first oldEnd newEnd) -> Not (passageRoot passage = 2)
rootDiffersFromOwner old restored passage same =
  case checkedBeginOwner (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (old 1) (old 2)
    (beginEdge (passageOldPacket passage)) of
    (row ** found) => absurd (trans (sym (trans (sym oldChildFrame) found)) sharedAbsent)
  where
    0 oldChildFrame : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool}
      {value = \_ => Unit} {world = Unit} {error = String} 2 (registry (old 1)) =
      lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool}
      {value = \_ => Unit} {world = Unit} {error = String} 2 (registry (old 0))
    oldChildFrame = checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 2
      (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (old 0) (old 1)
      (\equal => case equal of Refl impossible) (insertEdge (passageOldPacket passage))

    0 sharedAbsent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool}
      {value = \_ => Unit} {world = Unit} {error = String} 2 (registry (old 0)) = Nothing
    sharedAbsent = replace {p = \n => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool}
      {value = \_ => Unit} {world = Unit} {error = String} n (registry (old 0)) = Nothing}
      same (fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot passage)
        Root (passageComponent passage) (old 0) (restored 0) (passageEarlyRoot passage)))
