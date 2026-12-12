module DGamma.CP5L3R1InertEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CurrentGenerationBirthSpike
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The observed original row is clean Inactive: not installed excludes the
||| three installed constructors and endpoint health forbids failed Inactive.
export
0 l3r1WithdrawnFiberCleanInactive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) ->
  noFailedFibers state = True -> (selected : name) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} selected (registry state) = Just fiber ->
  installed (fiberLifecycle fiber) = False ->
  fiberLifecycle fiber = Inactive Nothing
l3r1WithdrawnFiberCleanInactive {name} {key} {world} {error} {value}
  nameEq state healthy selected fiber found notInstalled =
    clean (fiberLifecycle fiber) notInstalled
      (noFailureFromState nameEq state healthy selected fiber found)
  where
    0 clean : {deps : List key} -> {provision : CoeffectSpec key} ->
      (phase : Lifecycle key value world error name deps provision) ->
      installed phase = False ->
      (case phase of Inactive (Just failure) => False; _ => True) = True ->
      phase = Inactive Nothing
    clean (Inactive Nothing) Refl Refl = Refl
    clean (Inactive (Just _)) _ Refl impossible
    clean (Reloading _ _ _) Refl _ impossible
    clean (Active _ _) Refl _ impossible
    clean (Unloading _ _ _) Refl _ impossible
