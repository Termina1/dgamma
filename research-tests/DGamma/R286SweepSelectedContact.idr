module DGamma.R286SweepSelectedContact

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ClassifyOriginalBodyEdge
import DGamma.R285OriginalRoleHit
import DGamma.R285Sweep
import DGamma.R286InitialPending
import DGamma.R286SweepOriginalRole

%default total
%unbound_implicits off

||| Use the two blocks selected by the original adjacent request. Classify
||| the caller's exact left body member on that source: an owned activation
||| remains an activation, not an orchestration seed. The orchestration arm
||| tests contact against the selected right opening before running.
public export
0 r286SweepSelectedContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (leftCell : Transition l0 l1) ->
  OccursIn leftCell (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  Either
    (O19OwnedPaperLabel (actorLeft swap) (transitionAction leftCell) (transitionTag leftCell),
     (transitionAction leftCell = LAdvance (actorLeft swap), Either (transitionTag leftCell = LIterTag) (transitionTag leftCell = LFinishTag)))
    (role : R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftCell **
      Either
        (Not (S (locatedActionOrdinal (r285OriginalRoleHit role)) =
          transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
        (S (locatedActionOrdinal (r285OriginalRoleHit role)) =
           transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
         R285Sweep role (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
           (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
           (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)))
r286SweepSelectedContact nameEq keyEq protocol swap source blocks bundle safety unique leftCell member =
  case r279ClassifyOriginalBodyEdge nameEq keyEq (actorLeft swap) (actorRight swap) source
      (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (replayAligned bundle) leftCell member of
    Right activation => Left activation
    Left role => Right (role ** r286SweepOriginalRole bundle unique role
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
