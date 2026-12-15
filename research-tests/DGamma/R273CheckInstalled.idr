module DGamma.R273CheckInstalled

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R268NativeCut
import DGamma.R273UninstalledAt

%default total
%unbound_implicits off

||| Inspect all boundaries of the aligned native body, or return the
||| first measured boundary with an actual false installedness equation.
public export
0 r273CheckInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  Either (R273UninstalledAt nameEq owner trace) (InstalledTrace name key world error value nameEq keyEq owner trace)
r273CheckInstalled nameEq keyEq owner {first} NoTransitions AlignedEnd = read (installedAt @{nameEq} owner first) Refl
  where
    0 read : (observed : Bool) -> installedAt @{nameEq} owner first = observed ->
      Either (R273UninstalledAt nameEq owner (NoTransitions {state = first}))
        (InstalledTrace name key world error value nameEq keyEq owner (NoTransitions {state = first}))
    read False missing = Left (MkR273UninstalledAt Z (MkR268NativeCut first NoTransitions NoTransitions Refl Refl) missing)
    read True installed = Right (InstalledEnd installed)
r273CheckInstalled {name} {key} {world} {error} {value} nameEq keyEq owner {first} {last} _
    (AlignedStep {middle} action tag checked rest aligned) = read (installedAt @{nameEq} owner first) Refl
  where
    0 read : (observed : Bool) -> installedAt @{nameEq} owner first = observed ->
      Either (R273UninstalledAt nameEq owner (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) rest))
        (InstalledTrace name key world error value nameEq keyEq owner (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) rest))
    read False missing = Left (MkR273UninstalledAt Z (MkR268NativeCut first NoTransitions
      (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) rest) Refl Refl) missing)
    read True installed = case r273CheckInstalled nameEq keyEq owner rest aligned of
      Right remaining => Right (InstalledStep action tag checked rest installed remaining)
      Left (MkR273UninstalledAt slot (MkR268NativeCut stop segment later count exact) missing) =>
        Left (MkR273UninstalledAt (S slot)
          (MkR268NativeCut stop (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) segment) later
            (cong S count) (cong (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked)) exact)) missing)
