module DGamma.L2R75MacroEndpointFromFrames

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.L2R5Extensional
import DGamma.L2R13PacketEndpointTransport

%default total
%unbound_implicits off

||| R13 transports the local square through R72's actual matched suffix
||| frames. This result is indexed by the exact original/restored endpoints;
||| it does not identify extensional registries by propositional equality.
export
0 macroEndpointFromFrames :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) oldEnd newEnd
macroEndpointFromFrames actual = packetWholeEndpoints
  (coreContiguityFromLocalSquareFrames (oldFamily actual) (newFamily actual) (reachedPassage actual) (restoredSquare actual))
