module DGamma.R278AliasedControlExteriorBirth

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4TerminalRecovery
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R264ControlRow
import DGamma.R278PreControlBirth
import DGamma.R278ControlBirthRegion

%default total
%unbound_implicits off

||| An alias veto cannot be born in the selected right body. The returned
||| exterior birth is still the authentic birth in the strict pre-control
||| prefix, and agrees with this very row's parent and component.
public export
0 r278AliasedControlExteriorBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) ->
  (earlier : Transitions (blockStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) before) ->
  (later : Transitions afterState (blockEnd (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  appendTransitions earlier (MoreTransitions edge later) = blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  {controlled : name} -> {action : Action name key value world error} -> {control : O19LocalControl controlled action} ->
  (row : R264ControlRow nameEq keyEq (ChildOf (actorRight swap)) controlled control edge) ->
  controlled = actorLeft swap ->
  (birth : LocatedActionOccurrence (OInsert controlled (ChildOf (actorRight swap)) (fiberComponent (controlFiber row)))
      (appendTransitions (prefixToBlockOpening (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) earlier) **
    OccursIn (locatedTransition birth) (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
r278AliasedControlExteriorBirth nameEq keyEq protocol swap source blocks bundle safety unique edge earlier later same {controlled} row alias =
  consume (r278PreControlBirth nameEq keyEq protocol source bundle rightBlock edge earlier later same row)
  where
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 consume : (birth : LocatedActionOccurrence (OInsert controlled (ChildOf (actorRight swap)) (fiberComponent (controlFiber row)))
        (appendTransitions (prefixToBlockOpening rightBlock) earlier)) ->
      (sameBirth : LocatedActionOccurrence (OInsert controlled (ChildOf (actorRight swap)) (fiberComponent (controlFiber row)))
         (appendTransitions (prefixToBlockOpening rightBlock) earlier) **
       OccursIn (locatedTransition sameBirth) (traceBeforeBlock rightBlock))
    consume birth = case r278ControlBirthRegion rightBlock earlier (fiberComponent (controlFiber row)) birth of
      Left exterior => (birth ** exterior)
      Right inside => void (o19SanctionedRightBirthDistinctFromLeft nameEq keyEq protocol swap source blocks bundle safety unique
        (locatedTransition birth) (replace {p = OccursIn (locatedTransition birth)} same
          (appendLeftOccurrenceEmbedding earlier (MoreTransitions edge later) (locatedTransition birth) inside))
        controlled (ChildOf (actorRight swap)) (fiberComponent (controlFiber row)) (locatedAction birth) alias)
