module DGamma.CP5L3R44R16OneNativeRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13CrossedRosterExact
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReifyControlPacket
import DGamma.CP5L3R43RetireAtStamp
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reify actual Retire1 on each R16 word: edge 12 on the left and 13 on
||| the right. The current generation 1@2 is the same at both sites.
public export
0 l3r44R16OneNativeRetire : (side : Bool) ->
  (event : L3R43RetireAtStamp (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    (MkRegistrationGeneration 1 2) ** locatedActionOrdinal (retireOccurrence event) = (if side then 13 else 12))
l3r44R16OneNativeRetire side = case l3r13ReifyControlPacket (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r7FixtureReach side)))
  (replace {p = Elem ((if side then 13 else 12), False, MkRegistrationGeneration 1 2)}
    (sym (l3r13CrossedRosterExact side)) (member side)) of
      (packet ** row) => pack packet row
  where
    0 member : (order : Bool) -> Elem {a = (Nat, Bool, RegistrationGeneration Nat)} ((if order then 13 else 12), False, MkRegistrationGeneration 1 2)
      [(11, False, MkRegistrationGeneration 3 8),
       (12, False, if order then MkRegistrationGeneration 2 4 else MkRegistrationGeneration 1 2),
       (13, False, if order then MkRegistrationGeneration 1 2 else MkRegistrationGeneration 2 4)]
    member False = There Here
    member True = There (There Here)

    0 pack : (event : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
      l3r13PacketRow event = ((if side then 13 else 12), False, MkRegistrationGeneration 1 2) ->
      (native : L3R43RetireAtStamp (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
        (MkRegistrationGeneration 1 2) ** locatedActionOrdinal (retireOccurrence native) = (if side then 13 else 12))
    pack (MkLocatedGeneratedOrchestration actor False own cell parent found child site live scan current exact) row =
      (MkL3R43RetireAtStamp actor own cell parent found child site live scan
        (trans exact (cong (Just . snd . snd) row)) ** cong fst row)
    pack (MkLocatedGeneratedOrchestration _ True _ _ _ _ _ _ _ _ _ _) row =
      case cong (\triple => case triple of (_, removed, _) => removed) row of
        Refl impossible
