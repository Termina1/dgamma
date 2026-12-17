module DGamma.L2R91OriginalCutFreshness

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R90OriginalRootApartFromChild
import DGamma.L2R91BackwardPacketFreshness

%default total
%unbound_implicits off

||| Freshness is read from the exact selected old Root, then transported
||| with the two distinct original birth ordinals supplying root /= 5.
export
0 originalCutFreshness :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry (cutState cut)) = Nothing
originalCutFreshness root comp birth cut old unique =
  backwardPacketFreshness (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old)
    (oldRetired old) (actionBeforeState birth)) (originalPacket old) root (rootNotPacketActor old)
    (originalRootApartFromChild birth cut old unique)
    (fst (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries) root Root comp
      (actionBeforeState birth) (actionAfterState birth) (checkedLateRoot old)))
