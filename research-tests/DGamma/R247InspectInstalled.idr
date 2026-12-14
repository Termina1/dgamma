module DGamma.R247InspectInstalled

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect installedness at every boundary of this actual aligned tape,
||| including the endpoint. Alignment restores the exact checked witness
||| needed by InstalledStep; no persistence is inferred from endpoint data.
public export
0 r247InspectInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  Maybe (InstalledTrace name key world error value nameEq keyEq selected trace)
r247InspectInstalled nameEq keyEq selected {first} NoTransitions AlignedEnd =
  case decEq (installedAt @{nameEq} selected first) True of
    No _ => Nothing
    Yes installed => Just (InstalledEnd installed)
r247InspectInstalled nameEq keyEq selected {first} _ (AlignedStep action tag checked rest aligned) =
  case decEq (installedAt @{nameEq} selected first) True of
    No _ => Nothing
    Yes installed => case r247InspectInstalled nameEq keyEq selected rest aligned of
      Nothing => Nothing
      Just tail => Just (InstalledStep action tag checked rest installed tail)
