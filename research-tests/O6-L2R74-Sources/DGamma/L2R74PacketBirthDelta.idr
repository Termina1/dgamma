module DGamma.L2R74PacketBirthDelta

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R7CatalogBirth
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R74PacketMovedBirths

%default total
%unbound_implicits off

||| Compare the physical ordinals of the two decoded native occurrences,
||| not two metadata annotations or ranks with synthetic positions.
export
0 packetBirthDelta :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  locatedActionOrdinal (catalogBirthOccurrence (fst (packetMovedBirths actual))) =
    locatedActionOrdinal (catalogBirthOccurrence (snd (packetMovedBirths actual))) + 5
packetBirthDelta actual = trans (sym (catalogBirthOrdinal (fst (packetMovedBirths actual))))
  (cong (+ 5) (catalogBirthOrdinal (snd (packetMovedBirths actual))))
