module DGamma.R280OriginalLeftNextCell

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R278ExactOccurrenceSplit
import DGamma.R279OriginalLeftVetoAt
import DGamma.R280OriginalRightCell
import DGamma.R280LeftNextCell

%default total
%unbound_implicits off

||| Build the left-oriented interface from an already-returned left veto
||| and the requested right occurrence in the very same selected pair.
||| No rescan of the selector and no placement or swap assumption.
public export
0 r280OriginalLeftNextCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (leftCell : Transition l0 l1) ->
  (leftMember : OccursIn leftCell (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  Not (transitionAction leftCell = LAdvance (actorLeft swap),
    Either (transitionTag leftCell = LIterTag) (transitionTag leftCell = LFinishTag)) ->
  (rightCell : Transition r0 r1) ->
  (rightMember : OccursIn rightCell (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  R280LeftNextCell (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) leftCell rightCell leftMember rightMember
r280OriginalLeftNextCell nameEq keyEq protocol swap source blocks bundle safety leftCell leftMember refuses rightCell rightMember =
  MkR280LeftNextCell refuses
    (r279OriginalLeftVetoAt nameEq keyEq protocol swap source blocks bundle safety leftCell leftMember refuses)
    (r280OriginalRightCell nameEq keyEq (actorRight swap) (actorLeft swap) source
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (replayAligned bundle) rightCell rightMember)
    (r278ExactOccurrenceSplit leftCell (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) leftMember)
    (r278ExactOccurrenceSplit rightCell (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) rightMember)
    Refl Refl
