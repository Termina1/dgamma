module DGamma.R280SelectOriginalColumns

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.R277RightCoreVeto
import DGamma.R277SelectedColumnsCertificate
import DGamma.R277SourceSelectedColumns
import DGamma.R278NativeReached
import DGamma.R278ReachSelectedColumns
import DGamma.R279BodyOrchestrationAt
import DGamma.R279NoRightCoreVeto
import DGamma.R279OriginalLeftVetoAt

%default total
%unbound_implicits off

||| Branch on the original R277 return. Keep the actual left refusal and
||| its original role; the right refusal is impossible on this domain.
||| The success consumer receives this selection and the target it reaches.
public export
0 r280SelectOriginalColumns :
  {name, key, world, error, result : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (accept : (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
    R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected -> result) ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
     (OccursIn edge (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
      Not (transitionAction edge = LAdvance (actorLeft swap),
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)),
      R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) edge))
    result
r280SelectOriginalColumns nameEq keyEq protocol swap source blocks bundle safety unique accept =
  case r277SourceSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique of
    Left (a ** b ** edge ** (member, refuses)) =>
      Left (a ** b ** edge ** (member, refuses,
        r279OriginalLeftVetoAt nameEq keyEq protocol swap source blocks bundle safety edge member refuses))
    Right (Left (_ ** _ ** edge ** (member, veto))) =>
      void (r279NoRightCoreVeto nameEq keyEq protocol swap source blocks bundle safety unique edge member veto)
    Right (Right selected) =>
      Right (accept selected (r278ReachSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique selected))
