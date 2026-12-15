module DGamma.R253SafetyGuardPositive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import DGamma.R248CheckNoGeneratedChild
import DGamma.R248CheckSwapSafety
import DGamma.R248SwapOrderWitness
import DGamma.R251ReadJust
import DGamma.R253ChildGuardComplete
import DGamma.R253EarlyBeginGuard
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native geometry, both exclusions and early Begin are sufficient for
||| the exact safety guard at the occurrence chosen by the word selector.
public export
0 r253SafetyGuardPositive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (swap : AdjacentActorOrderSwap name before after) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (left : Elem (actorLeft swap) before) -> (right : Elem (actorRight swap) before) ->
  (order : BeforeIn (actorLeft swap) (actorRight swap) before) ->
  r248SwapOrderWitness swap = (left, right, order) ->
  transitionCount (betweenBlocks (decomposedBlocksFollowOrder blocks (actorLeft swap) (actorRight swap) left right order)) = Z ->
  NoGeneratedChild (actorRight swap) (blockBody (decomposedBlock blocks (actorLeft swap) left)) ->
  NoGeneratedChild (actorLeft swap) (blockBody (decomposedBlock blocks (actorRight swap) right)) ->
  CheckedEarlyApplication name key world error value nameEq keyEq
    (blockPreStart (decomposedBlock blocks (actorLeft swap) left)) (LBegin (actorRight swap)) LBeginTag ->
  isJust (r248CheckSwapSafety nameEq keyEq swap blocks premises) = True
r253SafetyGuardPositive {name} {key} {world} {error} {value} nameEq keyEq swap blocks premises left right order exact zero noLeft noRight early =
  gapDecision (decEq @{the (DecEq Nat) %search}
    (transitionCount (betweenBlocks (decomposedBlocksFollowOrder blocks (actorLeft swap) (actorRight swap) left right order))) Z) Refl
  where
    0 gapDecision :
      (observed : Dec (transitionCount (betweenBlocks (decomposedBlocksFollowOrder blocks (actorLeft swap) (actorRight swap) left right order)) = Z)) ->
      decEq @{the (DecEq Nat) %search}
        (transitionCount (betweenBlocks (decomposedBlocksFollowOrder blocks (actorLeft swap) (actorRight swap) left right order))) Z = observed ->
      isJust (r248CheckSwapSafety nameEq keyEq swap blocks premises) = True
    gapDecision (No notZero) observed = void (notZero zero)
    gapDecision (Yes measured) observed =
      test (r251ReadJust (r248CheckNoGeneratedChild nameEq (actorRight swap)
        (blockBody (decomposedBlock blocks (actorLeft swap) left))) (r253ChildGuardComplete nameEq noLeft))
        (r251ReadJust (r248CheckNoGeneratedChild nameEq (actorLeft swap)
          (blockBody (decomposedBlock blocks (actorRight swap) right))) (r253ChildGuardComplete nameEq noRight))
        (r251ReadJust (checkedEarlyApplicationObserved name key world error value nameEq keyEq
          (blockPreStart (decomposedBlock blocks (actorLeft swap) left)) (LBegin (actorRight swap)) LBeginTag
          (checkedApplyAction @{nameEq} @{keyEq} (LBegin (actorRight swap))
            (blockPreStart (decomposedBlock blocks (actorLeft swap) left))) Refl)
          (r253EarlyBeginGuard nameEq keyEq (actorRight swap) (blockPreStart (decomposedBlock blocks (actorLeft swap) left)) early))
      where
        0 test :
          (safeLeft : NoGeneratedChild (actorRight swap) (blockBody (decomposedBlock blocks (actorLeft swap) left)) **
            r248CheckNoGeneratedChild nameEq (actorRight swap) (blockBody (decomposedBlock blocks (actorLeft swap) left)) = Just safeLeft) ->
          (safeRight : NoGeneratedChild (actorLeft swap) (blockBody (decomposedBlock blocks (actorRight swap) right)) **
            r248CheckNoGeneratedChild nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorRight swap) right)) = Just safeRight) ->
          (atCut : CheckedEarlyApplication name key world error value nameEq keyEq
              (blockPreStart (decomposedBlock blocks (actorLeft swap) left)) (LBegin (actorRight swap)) LBeginTag **
            checkedEarlyApplicationObserved name key world error value nameEq keyEq
              (blockPreStart (decomposedBlock blocks (actorLeft swap) left)) (LBegin (actorRight swap)) LBeginTag
              (checkedApplyAction @{nameEq} @{keyEq} (LBegin (actorRight swap))
                (blockPreStart (decomposedBlock blocks (actorLeft swap) left))) Refl = Just atCut) ->
          isJust (r248CheckSwapSafety nameEq keyEq swap blocks premises) = True
        test (_ ** leftPassed) (_ ** rightPassed) (_ ** earlyPassed) =
          rewrite exact in rewrite observed in rewrite leftPassed in rewrite rightPassed in rewrite earlyPassed in Refl
