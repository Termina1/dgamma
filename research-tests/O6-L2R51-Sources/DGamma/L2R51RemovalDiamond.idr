module DGamma.L2R51RemovalDiamond

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionRelationalBoundary
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Use the complete ordered binding list and ambient state, not equality
||| of erased registry uniqueness certificates or of native edge proofs.
export
0 endpointFromOrderedBindings : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (left, right : SystemState name key value world error) ->
  (0 sameWorld : worldState left = worldState right) ->
  (0 sameRows : bindings (registry left) = bindings (registry right)) ->
  (0 valid : registryWellFormed @{ne} @{ke} right = True) ->
  RelationalReplayEndpoint name key world error value ne ke left right
endpointFromOrderedBindings {name} {key} {world} {error} {value} ne ke
    left right sameWorld sameRows valid = MkRelationalReplayEndpoint
  (effectsEquivalent agreement) (controlsEquivalent agreement) valid
  where
    0 agreement : SystemEquivalent name key world error value ne ke left right
    agreement = runtimeSnapshotGivesSystemEquivalent ne ke left right
      (cong2 (MkRuntimeSnapshot {name} {key} {world} {error} {value}) sameWorld sameRows)

||| Transpose two supplied, genuinely checked distinct removals. Each
||| post-pair state is prescribed by its own evaluator equation; distinct
||| deletion commutation proves agreement, not equality of paths.
export
0 checkedRemovalDiamond : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ambient : world) ->
  (source : Registry name key value world error) ->
  (a, b : name) -> (0 apart : Not (a = b)) ->
  (0 ab1 : checkedApplyAction @{ne} @{ke} (ORemove a) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a source))) ->
  (0 ab2 : checkedApplyAction @{ne} @{ke} (ORemove b) (MkSystemState ambient (deleteBinding @{ne} a source)) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source)))) ->
  (0 ba1 : checkedApplyAction @{ne} @{ke} (ORemove b) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b source))) ->
  (0 ba2 : checkedApplyAction @{ne} @{ke} (ORemove a) (MkSystemState ambient (deleteBinding @{ne} b source)) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source)))) ->
  (diamond : LocalRelationalDiamond name key world error value ne ke
    (Fired ne ke (ORemove a) ORemoveTag ab1) (Fired ne ke (ORemove b) ORemoveTag ab2) **
    (the (cut : SystemState name key value world error ** Transitions (MkSystemState ambient source) cut)
      (swappedFinal diamond ** MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)) =
     (MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source)) **
        MoreTransitions (Fired ne ke (ORemove b) ORemoveTag ba1)
          (MoreTransitions (Fired ne ke (ORemove a) ORemoveTag ba2) NoTransitions))))
checkedRemovalDiamond {name} {key} {world} {error} {value} ne ke ambient source a b apart ab1 ab2 ba1 ba2 =
  (MkLocalRelationalDiamond _ _
    (Fired ne ke (ORemove b) ORemoveTag ba1) (Fired ne ke (ORemove a) ORemoveTag ba2)
    (AlignedStep (ORemove b) ORemoveTag ba1 _ (AlignedStep (ORemove a) ORemoveTag ba2 NoTransitions AlignedEnd))
    Refl Refl Refl Refl
    (\impossibleStep => void (noActivation b ab2 impossibleStep))
    (\impossibleStep => void (noActivation a ab1 impossibleStep))
    (\_ => PaperRemoveStep Refl) (\_ => PaperRemoveStep Refl)
    (CandidateOrchestrationOrchestration (PaperRemoveStep Refl) (PaperRemoveStep Refl)
      (\_, _, _, _, _, _, eq, _ => case eq of Refl impossible)
      (\_, _, _, _, _, _, eq, _ => case eq of Refl impossible))
    (replayedEffects endpoint) (replayedControls endpoint) (replayedWellFormed endpoint) ** Refl)
  where
    0 noActivation : (n : name) -> {0 before, after : SystemState name key value world error} ->
      (0 eq : checkedApplyAction @{ne} @{ke} (ORemove n) before = Just (ORemoveTag, after)) ->
      PaperActivationStep (Fired {before = before} {afterState = after} ne ke (ORemove n) ORemoveTag eq) -> Void
    noActivation n eq (PaperBeginStep action tag) = case action of Refl impossible
    noActivation n eq (PaperIterStep action tag) = case action of Refl impossible
    noActivation n eq (PaperFinishStep action tag) = case action of Refl impossible
    0 endpoint : RelationalReplayEndpoint name key world error value ne ke
      (MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source)))
      (MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source)))
    endpoint = endpointFromOrderedBindings ne ke _ _ Refl
      (deleteBindingDistinctCommuteBindings ne b a (\same => apart (sym same)) source)
      (checkedActionTargetValid ne ke (ORemove a) _ _ ORemoveTag ba2)
