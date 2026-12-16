module DGamma.R279NoRightCoreVeto

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R277RightCoreVeto
import DGamma.R278RightVetoLifecycleOnly
import DGamma.R279OriginalBodyOwnedPaper

%default total
%unbound_implicits off

||| The right-body veto returned by R277 is uninhabited on its original
||| domain. This is not a right-placement producer or a left-body theorem.
public export
0 r279NoRightCoreVeto :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  Not (R277RightCoreVeto nameEq keyEq (actorLeft swap) (actorRight swap) edge)
r279NoRightCoreVeto nameEq keyEq protocol swap source blocks bundle safety unique edge member veto =
  case r278RightVetoLifecycleOnly nameEq keyEq protocol swap source blocks bundle safety unique edge member veto of
    (life, rejects) => rejects (r279OriginalBodyOwnedPaper nameEq keyEq (actorRight swap) (actorLeft swap) source
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (replayAligned bundle) edge member life)
