module DGamma.R290ClassifySelectedBoundary

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ClassifyOriginalBodyEdge
import DGamma.R286OriginalBegin
import DGamma.R290LastStrictContact
import DGamma.R290NativeRoleAt
import DGamma.R290ReadNativeRole

%default total
%unbound_implicits off

||| Use the selected source order's measured gap to produce the last
||| strict left incidence, then classify that very edge on its own
||| original tape. Both the coordinate and exact native row survive.
public export
0 r290ClassifySelectedBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  Either (transitionCount (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) = Z)
    (slot : Nat ** hit : O19OccurrenceAt name key world error value source
        (transitionCount (prefixToBlockOpening (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + slot) **
      (S slot = transitionCount (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
       OccursIn (locatedTransition (atLocation hit)) (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
       S (locatedActionOrdinal (atLocation hit)) = locatedActionOrdinal
         (r286OriginalBegin (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
       Either
         (O19OwnedPaperLabel (actorLeft swap) (transitionAction (locatedTransition (atLocation hit))) (transitionTag (locatedTransition (atLocation hit))),
          (transitionAction (locatedTransition (atLocation hit)) = LAdvance (actorLeft swap),
           Either (transitionTag (locatedTransition (atLocation hit)) = LIterTag) (transitionTag (locatedTransition (atLocation hit)) = LFinishTag)))
         (role : R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (locatedTransition (atLocation hit)) **
          R290NativeRoleAt (orchestrationOrigin role))))
r290ClassifySelectedBoundary nameEq keyEq protocol swap source blocks bundle safety =
  case r290LastStrictContact (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
      (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) of
    Left empty => Left empty
    Right (slot ** hit ** (terminal, member, contact)) =>
      case r279ClassifyOriginalBodyEdge nameEq keyEq (actorLeft swap) (actorRight swap) source
          (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (replayAligned bundle)
          (locatedTransition (atLocation hit)) member of
        Right life => Right (slot ** hit ** (terminal, member, contact, Left life))
        Left role => Right (slot ** hit ** (terminal, member, contact, Right (role ** r290ReadNativeRole role)))
