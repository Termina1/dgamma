module DGamma.CP5L3R14EmptySortedIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Hole-free sorting terminal with no moving blocks. The actual input
||| placement (not a synthetic external word) remains a premise.
public export
0 l3r14EmptySortedIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (tape : Transitions initial finalState) ->
  (replay : ReplayInvariantBundle name key world error value protocol nameEq keyEq tape) ->
  (linear : LinearizesSupport name key world error value nameEq keyEq finalState []) ->
  LifecycleActorsCovered [] tape ->
  CanonicalInputPlacement name key world error value nameEq keyEq finalState [] tape tape ->
  SortedClosingFreeTrace name key world error value protocol nameEq keyEq tape (MkSupportOrderingCapital [] linear)
l3r14EmptySortedIdentity protocol nameEq keyEq tape replay linear coverage placement =
  MkSortedClosingFreeTrace finalState tape
    (finiteDerivationReplayCorrespondence (the (FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq tape tape) FiniteAdjacentSwapDone))
    FiniteAdjacentSwapDone replay (sameExternalOrchestrationReflexiveSpike nameEq tape)
    (\actor, member => void (uninhabited member))
    (\earlier, later, member, _, _ => void (uninhabited member))
    (\earlier, later, member, _, _, _, _, _, _ => void (uninhabited member))
    coverage placement
    (MkCanonicalEndpointRelation [] [] (effectStateReflexive keyEq (projectEffectState @{nameEq} finalState))
      (\actor, outside => fiberControlMaybeReflexive (lookupFiber @{nameEq} actor (registry finalState)))
      (\actor, member => void (uninhabited member)) (\actor, member => void (uninhabited member)))
    Refl Refl
    (MkCanonicalRegistrationCorrespondence id (\birth => Right (birth ** Refl))
      (\left, right, same => same) (\generation, member => void (uninhabited member)))
