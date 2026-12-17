module DGamma.L2R87ReadRestoredReleaseAnchor

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R87RestoredPrefixRelease
import DGamma.L2R87RestoredReleaseAnchorPresent

%default total
%unbound_implicits off

||| Read the maximum from the actual restored anchor scan. The erased
||| license only rules out Nothing; its release is not the selected cut.
export
readRestoredReleaseAnchor :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 license : RestoredPrefixRelease actual) ->
  Subset Nat (\anchor => anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor)
readRestoredReleaseAnchor actual license = observe
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual)))) Refl
  where
    observe : (seen : Maybe Nat) -> (0 exact : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual))) = seen) ->
      Subset Nat (\anchor => anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
        (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor)
    observe Nothing exact = void (restoredReleaseAnchorPresent actual license exact)
    observe (Just anchor) exact = Element anchor exact
