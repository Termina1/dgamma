module DGamma.R278AliasedRemoveImpossible

import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R278SourceSplitAtBodyCut
import DGamma.R278RemovedAbsentAtFinal
import DGamma.R278BlockFinalPresent

%default total
%unbound_implicits off

||| Exclude an actual right Remove of the opposite selected actor at this
||| exact cut. Removal plus no later rebirth contradicts final presence.
||| No clean/nonretired conclusion is drawn from supportedActiveAt.
public export
0 r278AliasedRemoveImpossible :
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
  {controlled : name} ->
  R264ControlRow nameEq keyEq (ChildOf (actorRight swap)) controlled LocalRemove edge -> controlled = actorLeft swap -> Void
r278AliasedRemoveImpossible nameEq keyEq protocol swap source blocks bundle safety unique edge earlier later same {controlled} row alias =
  case r278BlockFinalPresent nameEq (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) of
    (finalRow ** found) => nothingIsNotJust (trans (sym (trans
      (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last)) (sym alias)) absent)) found)
  where
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry last) = Nothing
    absent = r278RemovedAbsentAtFinal nameEq keyEq protocol source bundle unique
      (appendTransitions (prefixToBlockOpening rightBlock) earlier) edge (appendTransitions later (traceAfterBlock rightBlock))
      (r278SourceSplitAtBodyCut rightBlock edge earlier later same) row
