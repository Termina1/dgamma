module DGamma.R277RightCoreChildDistinct

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike

%default total
%unbound_implicits off

||| A checked native Child Insert in the literal right core is a birth
||| after the original left opening. Carry its membership through the
||| actual source cut before applying the sanctioned birth exclusion.
public export
0 r277RightCoreChildDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, last, coreEnd : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (core : Transitions (blockStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) coreEnd) ->
  (tail : Transitions coreEnd (blockEnd (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  appendTransitions core tail = blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  {before, afterState : SystemState name key value world error} ->
  (edge : Transition before afterState) -> OccursIn edge core ->
  (child : name) -> (component : Component key value world error) ->
  transitionAction edge = OInsert child (ChildOf (actorRight swap)) component -> Not (child = actorLeft swap)
r277RightCoreChildDistinct nameEq keyEq protocol swap source blocks bundle safety unique core tail exact edge there child component request =
  o19SanctionedRightBirthDistinctFromLeft nameEq keyEq protocol swap source blocks bundle safety unique edge
    (replace {p = OccursIn edge} exact (appendLeftOccurrenceEmbedding core tail edge there))
    child (ChildOf (actorRight swap)) component request
