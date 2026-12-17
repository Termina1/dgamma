module DGamma.L2R85OriginalFourFresh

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
import DGamma.L2R85RootDiffersFromOwner

%default total
%unbound_implicits off

||| Thread the shared early-Root absence through exactly the old Child,
||| Begin, Finish, and Retire, on their actual source and target indices.
export
0 originalFourFresh :
  (old, restored : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage old restored first oldEnd newEnd) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit}
    {world = Unit} {error = String} (passageRoot passage) (registry (old 4)) = Nothing
originalFourFresh old restored passage =
  trans (frame (ORetire 5) ORetireTag 3 4 (rootDiffersFromChild old restored passage) (retireEdge (passageOldPacket passage)))
    (trans (frame (LAdvance 2) LFinishTag 2 3 (rootDiffersFromOwner old restored passage) (finishEdge (passageOldPacket passage)))
      (trans (frame (LBegin 2) LBeginTag 1 2 (rootDiffersFromOwner old restored passage) (beginEdge (passageOldPacket passage)))
        (trans (frame (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag 0 1
          (rootDiffersFromChild old restored passage) (insertEdge (passageOldPacket passage)))
          (fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries)
            (passageRoot passage) Root (passageComponent passage) (old 0) (restored 0) (passageEarlyRoot passage))))))
  where
    0 frame : (op : Action Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) -> (i, j : Nat) ->
      (0 foreign : Not (passageRoot passage = actionOwner op)) ->
      (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} op (old i) = Just (tag, old j)) ->
      lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit}
        {error = String} (passageRoot passage) (registry (old j)) =
      lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit}
        {error = String} (passageRoot passage) (registry (old i))
    frame op tag i j = checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passageRoot passage) op tag (old i) (old j)
