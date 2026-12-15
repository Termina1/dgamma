module DGamma.L2R81OriginalDistanceFromRestoration

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74PacketDistanceOutcome
import DGamma.L2R74PacketSelectedDistance
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75AnchoredPacketMacro

%default total
%unbound_implicits off

||| Use the admitted observed anchor to select the original R74 positive
||| distance branch on the exact supplied original tape.
export
0 originalDistanceFromRestoration :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 admitted : AnchoredPacketMacro actual) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (transitionCount (passagePrefix (reachedPassage actual)) + 5) =
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) + 5
originalDistanceFromRestoration actual@(MkRestoredPassage oldStates newStates passage Refl _ _ _) admitted =
  case replace {p = \seen => PacketDistanceOutcome seen
      (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (oldPacketTrail oldStates newStates passage)
        (transitionCount (passagePrefix passage) + 5))
      (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail oldStates newStates passage)
        (transitionCount (passagePrefix passage)))} (macroAnchorExact admitted) (packetSelectedDistance actual) of
    PacketAnchored _ _ exact => exact
