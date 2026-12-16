module DGamma.R278RightVetoLifecycleOnly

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
import DGamma.R278LocalizeRightVeto
import DGamma.R278AliasedRetireImpossible

%default total
%unbound_implicits off

||| On the original R277 source domain, a remaining right veto is exactly
||| the nonpaper lifecycle case. The Retire branch is eliminated by original
||| final quietness, not by treating Retire as removal or a replay license.
public export
0 r278RightVetoLifecycleOnly :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  R277RightCoreVeto nameEq keyEq (actorLeft swap) (actorRight swap) edge ->
  (isLifecycleAction (transitionAction edge) = True, Not (O19OwnedPaperLabel (actorRight swap) (transitionAction edge) (transitionTag edge)))
r278RightVetoLifecycleOnly nameEq keyEq protocol swap source blocks bundle safety unique edge member veto =
  case r278LocalizeRightVeto nameEq keyEq protocol swap source blocks bundle safety unique edge member veto of
    Left lifecycle => lifecycle
    Right (controlled ** row ** earlier ** later ** birth ** ((alias, same), _)) =>
      void (r278AliasedRetireImpossible nameEq keyEq protocol swap source blocks bundle safety unique edge earlier later same row alias)
