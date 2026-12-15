module DGamma.R259LicensedPairNotRefused

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AttachedPairsSpike
import DGamma.R259ActivationKind
import DGamma.R259ActivationFacts
import DGamma.R259ActivationReadBack
import DGamma.R259PairRefusal
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259LicensedPairNotRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, middle, last, earlyEnd : SystemState name key value world error} ->
  {root : name} -> (edge : Transition middle last) ->
  R259ActivationKind (transitionAction edge) (transitionTag edge) -> Not (transitionActor edge = root) ->
  checkedApplyAction @{nameEq} @{keyEq} (transitionAction edge) first = Just (transitionTag edge, earlyEnd) ->
  Not (R259PairRefusal nameEq keyEq first root edge)
r259LicensedPairNotRefused edge kind distinct ready (R259PairExternal external) =
  absurd (trans (sym (snd (r259ActivationFacts edge kind Refl Refl))) (o19AttachedRootNonLifecycle external))
r259LicensedPairNotRefused edge kind distinct ready (R259PairUnsupported _ unreadable) =
  case trans (sym (r259ActivationReadBack kind)) unreadable of Refl impossible
r259LicensedPairNotRefused edge kind distinct ready (R259PairCollision _ equalActor) = distinct equalActor
r259LicensedPairNotRefused edge kind distinct ready (R259PairMissing _ _ absent) =
  case trans (sym ready) absent of Refl impossible
r259LicensedPairNotRefused edge kind distinct ready (R259PairChanged _ _ actual end changed different) =
  different (cong fst (justInjective (trans (sym changed) ready)))
