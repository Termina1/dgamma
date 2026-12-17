module DGamma.L2R74PacketSelectedDistance

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74MovedCoordinates
import DGamma.L2R74MovedTargetCap
import DGamma.L2R74MinusGap
import DGamma.L2R74PacketDistanceOutcome

%default total
%unbound_implicits off

||| Inspect the actual anchor on the restored tape. In the anchored branch
||| prove the old coordinate positive and the strict exact-five decrease.
||| If the anchor is absent both native distance readings are zero.
export
0 packetSelectedDistance :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  PacketDistanceOutcome
    (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual))))
    (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual)) + 5))
    (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual))))
packetSelectedDistance {oldEnd} {newEnd} actual@(MkRestoredPassage oldStates newStates passage _ _ _ _) =
  assemble (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) new cut) Refl
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 old : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (oldPacketTape oldStates newStates passage)
    old = oldPacketTrail oldStates newStates passage

    0 new : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (restoredPacketTape oldStates newStates passage)
    new = restoredPacketTrail oldStates newStates passage

    0 target : Nat
    target = targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) new cut

    0 difference : (a : Nat) -> (0 exact : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) new cut = Just a) ->
      minus (cut + 5) target = minus cut target + 5
    difference a exact = minusGap cut target 5 (movedTargetCap actual a exact)

    0 plusFive : (n : Nat) -> LT n (n + 5)
    plusFive n = replace {p = LTE (S n)} (plusSuccRightSucc n 4) (LTESucc (lteAddRight n))

    0 assemble : (seen : Maybe Nat) -> (0 exact : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) new cut = seen) ->
      PacketDistanceOutcome seen
        (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) old (cut + 5))
        (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) new cut)
    assemble Nothing exact = rewrite trans (fst (movedCoordinates actual)) exact in rewrite exact in PacketUnanchored
    assemble (Just anchor) exact = rewrite trans (fst (movedCoordinates actual)) exact in rewrite exact in
      rewrite snd (movedCoordinates actual) in
      PacketAnchored
        (transitive (LTESucc LTEZero) (replace {p = LTE (S (minus cut target))}
          (sym (difference anchor exact)) (plusFive (minus cut target))))
        (replace {p = LTE (S (minus cut target))} (sym (difference anchor exact)) (plusFive (minus cut target)))
        (difference anchor exact)
