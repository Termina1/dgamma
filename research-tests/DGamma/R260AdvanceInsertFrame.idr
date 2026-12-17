module DGamma.R260AdvanceInsertFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdvanceObservationSpike
import DGamma.CP5O19OpeningPropagationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Fresh Inactive insertion preserves the foreign row and every resolver
||| result. Reconstruct the exact Advance rule with its real earlier domain.
public export
0 r260AdvanceInsertFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) ->
  (rows : Registry name key value world error) ->
  {leftTag, tag : RuleTag} -> {middle : SystemState name key value world error} ->
  ForeignInsertPlanView name key world error value nameEq keyEq root Root component ambient rows leftTag middle ->
  Not (actor = root) ->
  PaperAdvanceSource name key world error value nameEq keyEq actor tag middle ->
  isJust (partialEffectMapFor nameEq keyEq (LAdvance actor) tag middle
    (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState ambient rows)))) = True ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState ambient rows) = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState ambient rows) (LAdvance actor) tag
r260AdvanceInsertFrame {name} {key} {world} {error} {value} nameEq keyEq root actor component ambient rows {tag}
    (MkForeignInsertPlanView absent _) distinct native defined wellFormed =
  o19CheckObservedRawMove nameEq keyEq (LAdvance actor) tag (MkSystemState ambient rows) wellFormed
    (o19AdvanceBeforeObservedCut nameEq keyEq actor (MkSystemState ambient rows)
      (MkSystemState ambient (insertBinding @{nameEq} root (freshFiber component Root) rows absent)) tag
      (\deps => resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps rows)
      (\_ => Refl)
      (\deps => resolveViewInactiveInsert nameEq keyEq deps root component Root rows absent)
      (sym (lookupInsertOther @{nameEq} actor root distinct (freshFiber component Root) rows absent)) native defined)
