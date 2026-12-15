module DGamma.L2R75ExactPacketLex

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.CP3
import DGamma.L2R6Anchors
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R74PacketRootLex
import DGamma.L2R75OriginalMacroTrail

%default total
%unbound_implicits off

||| The selected coordinate is for the requested Root, not a row with
||| coincidentally the same rank. Both complete vectors retain their R74
||| catalog equalities, now indexed by the exact input and output tapes.
export
0 exactPacketLex :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (anchor : Nat) ->
  (0 anchored : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor) ->
  NativeCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
exactPacketLex actual@(MkRestoredPassage oldStates newStates passage Refl Refl _ _) anchor anchored =
  packetRootLex actual anchor anchored
