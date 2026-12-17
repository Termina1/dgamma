module DGamma.L2R74MovedTargetCap

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R31CausalAnchor
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R74TargetAtJoinedRoot
import DGamma.L2R74TargetRows
import DGamma.L2R74AnchoredTargetCap

%default total
%unbound_implicits off

||| Use the restored root's authentic observed anchor, not a supplied
||| target bound. Prefix catalog slots provide the bound for this branch.
export
0 movedTargetCap :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (anchor : Nat) ->
  (0 anchored : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor) ->
  LTE (targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual)))) (transitionCount (passagePrefix (reachedPassage actual)))
movedTargetCap actual@(MkRestoredPassage oldStates newStates passage _ _ _ _) anchor anchored =
  replace {p = \n => LTE n cut} (sym (trans target
    (cong (\seen => targetRows (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage))
      seen (scanRootCatalog 0 (passagePrefixTrail passage))) anchored)))
    (anchoredTargetCap (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) anchor
      (anchorDoesNotSeeFuture (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail oldStates newStates passage) cut anchor anchored))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 target : targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail oldStates newStates passage) cut =
      targetRows (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage))
        (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail oldStates newStates passage) cut)
        (scanRootCatalog 0 (passagePrefixTrail passage))
    target = targetAtJoinedRoot (newQuietExtension actual) (passagePrefixTrail passage) (restoredPacketTrail oldStates newStates passage)
      (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))
      (scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage)) (newCatalogSplit oldStates newStates passage)
