module DGamma.L2R81MixedSelectedDistanceFromRestoration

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
import DGamma.L2R74QuietExtension
import DGamma.L2R74MovedTargetCap
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R81MixedCoordinatesFromRestoration
import DGamma.L2R81AnchoredGapDistance

%default total
%unbound_implicits off

||| Need an admitted restoration and a quiet, already reached mixed tape,
||| not a successful primitive rank check. Its physical displacement is
||| exactly the excess of its selected distance over the restoration's.
export
0 mixedSelectedDistanceFromRestoration :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (0 admitted : AnchoredPacketMacro actual) ->
  (middle : MixedPacketRead actual slot) ->
  (0 quiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape middle)) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)
      (transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot)) =
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual))) + S (finToNat slot)
mixedSelectedDistanceFromRestoration {actual} {slot} admitted middle quiet = case mixedCoordinatesFromRestoration middle quiet of
  (sameAnchor, sameTarget) => snd (anchoredGapDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) (finToNat slot) (macroAnchor admitted)
    (trans sameAnchor (macroAnchorExact admitted)) (macroAnchorExact admitted) sameTarget
    (movedTargetCap actual (macroAnchor admitted) (macroAnchorExact admitted)))
