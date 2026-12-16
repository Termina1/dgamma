module DGamma.R278LocalizeRightVeto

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
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R277RightCoreVeto
import DGamma.R278ExactOccurrenceSplit
import DGamma.R278AliasedControlExteriorBirth
import DGamma.R278AliasedRemoveImpossible
import DGamma.R278CheckedRetireKeepsRow

%default total
%unbound_implicits off

||| Refine the exact R277 refusal without turning it into replay admission.
||| Nonpaper lifecycle stays refused. A control veto must be a Retire with
||| an exterior ChildOf-right birth and a real, still-present post-cut row.
public export
0 r278LocalizeRightVeto :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  R277RightCoreVeto nameEq keyEq (actorLeft swap) (actorRight swap) edge ->
  Either (isLifecycleAction (transitionAction edge) = True, Not (O19OwnedPaperLabel (actorRight swap) (transitionAction edge) (transitionTag edge)))
    (controlled : name ** row : R264ControlRow nameEq keyEq (ChildOf (actorRight swap)) controlled LocalRetire edge **
     earlier : Transitions (blockStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) before **
     later : Transitions afterState (blockEnd (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) **
     birth : LocatedActionOccurrence (OInsert controlled (ChildOf (actorRight swap)) (fiberComponent (controlFiber row)))
       (appendTransitions (prefixToBlockOpening (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) earlier) **
     ((controlled = actorLeft swap, appendTransitions earlier (MoreTransitions edge later) = blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
      (OccursIn (locatedTransition birth) (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
       (lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry afterState) = Just (retireFiber (controlFiber row)),
        isActive (fiberLifecycle (retireFiber (controlFiber row))) = isActive (fiberLifecycle (controlFiber row))))))
r278LocalizeRightVeto nameEq keyEq protocol swap source blocks bundle safety unique edge member (R277RightLifecycleVeto lifecycle notPaper) =
  Left (lifecycle, notPaper)
r278LocalizeRightVeto nameEq keyEq protocol swap source blocks bundle safety unique edge member (R277RightControlVeto controlled LocalRemove row alias) =
  case r278ExactOccurrenceSplit edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) member of
    (earlier ** later ** same) => void (r278AliasedRemoveImpossible nameEq keyEq protocol swap source blocks bundle safety unique edge earlier later same row alias)
r278LocalizeRightVeto nameEq keyEq protocol swap source blocks bundle safety unique edge member (R277RightControlVeto controlled LocalRetire row alias) =
  case r278ExactOccurrenceSplit edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) member of
    (earlier ** later ** same) =>
      case r278AliasedControlExteriorBirth nameEq keyEq protocol swap source blocks bundle safety unique edge earlier later same row alias of
        (birth ** exterior) => Right (controlled ** row ** earlier ** later ** birth **
          ((alias, same), (exterior, r278CheckedRetireKeepsRow nameEq row)))
