module DGamma.L2R74PacketOmegaConfinement

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R9OrdinalScan
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74OldQuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74QuietOmegaConfinement

%default total
%unbound_implicits off

||| On both exact R72 tapes, every unrestricted omega release hit for
||| every payload is strictly before the very same physical prefix cut.
export
0 packetOmegaConfinement :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (seed : Component Bool (\_ => Unit) Unit String) -> (slot : Nat) ->
  (Elem slot (releaseOrdinalScan (fst fixtureDictionaries) (snd fixtureDictionaries) seed
      (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))) ->
    LT slot (transitionCount (passagePrefix (reachedPassage actual))),
   Elem slot (releaseOrdinalScan (fst fixtureDictionaries) (snd fixtureDictionaries) seed
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))) ->
    LT slot (transitionCount (passagePrefix (reachedPassage actual))))
packetOmegaConfinement actual@(MkRestoredPassage oldStates newStates passage Refl _ _ _) seed slot =
  (\old => quietOmegaConfinement (oldQuietExtension actual) (oldPacketTrail oldStates newStates passage) seed slot old,
   \new => quietOmegaConfinement (newQuietExtension actual) (restoredPacketTrail oldStates newStates passage) seed slot new)
