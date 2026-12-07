module DGamma.R213RegistrationSpine

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.CP3
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only these action/tag combinations can begin parent recovery.
public export
recoveryOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> RuleTag -> Maybe name
recoveryOwner (LLeave parent) tag = Just parent
recoveryOwner (LDivert parent) tag = Just parent
recoveryOwner (LAdvance parent) LDivertTag = Just parent
recoveryOwner (LAdvance parent) LRaiseTag = Just parent
recoveryOwner _ _ = Nothing

||| Native recovery evidence implies the scalar classification on this edge.
export
0 recoveryOwnerSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, next : SystemState name key value world error} ->
  (step : Transition first next) -> (parent : name) ->
  ParentRecoveryStep parent step ->
  recoveryOwner (transitionAction step) (transitionTag step) = Just parent
recoveryOwnerSound step parent (ParentLeaves action) = rewrite action in Refl
recoveryOwnerSound step parent (ParentDivertsBefore action) = rewrite action in Refl
recoveryOwnerSound step parent (ParentDivertsAfter action tag) = rewrite action in rewrite tag in Refl
recoveryOwnerSound step parent (ParentRaises action tag) = rewrite action in rewrite tag in Refl
