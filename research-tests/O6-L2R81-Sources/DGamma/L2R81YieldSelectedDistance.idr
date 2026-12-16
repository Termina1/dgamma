module DGamma.L2R81YieldSelectedDistance

import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74MovedTargetCap
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R81YieldMovedCoordinates
import DGamma.L2R81AnchoredGapDistance

%default total
%unbound_implicits off

||| Use the admitted restoration's observed Just anchor and its existing
||| target cap. Saturating Nat subtraction loses no width at this birth.
export
0 yieldSelectedDistance :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) -> (completed : FirstFourPacketLegs actual) ->
  (LT (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual))))
    (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
      (transitionCount (passagePrefix (reachedPassage actual)) + 1)),
   rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
      (transitionCount (passagePrefix (reachedPassage actual)) + 1) =
   rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual))) + 1)
yieldSelectedDistance {actual} admitted completed = case yieldMovedCoordinates completed of
  (sameAnchor, sameTarget) => anchoredGapDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (reachedOne completed)) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) 0 (macroAnchor admitted)
    (trans sameAnchor (macroAnchorExact admitted)) (macroAnchorExact admitted) sameTarget
    (movedTargetCap actual (macroAnchor admitted) (macroAnchorExact admitted))
