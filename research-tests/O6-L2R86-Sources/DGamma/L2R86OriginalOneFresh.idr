module DGamma.L2R86OriginalOneFresh

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R85CheckedForeignLookup
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R85RootDiffersFromChild

%default total
%unbound_implicits off

||| Freshness immediately after the actual original Child5 birth follows
||| from the common early Root's absence and its foreign lookup frame.
export
0 originalOneFresh :
  (old, restored : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage old restored first oldEnd newEnd) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit}
    {world = Unit} {error = String} (passageRoot passage) (registry (old 1)) = Nothing
originalOneFresh old restored passage =
  trans (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passageRoot passage) (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (old 0) (old 1)
    (rootDiffersFromChild old restored passage) (insertEdge (passageOldPacket passage)))
    (fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passageRoot passage) Root (passageComponent passage) (old 0) (restored 0) (passageEarlyRoot passage)))
