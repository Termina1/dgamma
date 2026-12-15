module DGamma.R264ReadFirstBundleRoot

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247FirstForcedRelease
import DGamma.R264FirstBundleRoot
import DGamma.R264ReadBundle
import DGamma.R264ReadRegistrationHead
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the checked original insertion and R247's empty-history release
||| readback. A first control would require membership in the empty list.
public export
0 r264ReadFirstBundleRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  AlignedTransitions name key world error value nameEq keyEq bundle ->
  OrderedForcedRootBundle nameEq owner core [] bundle -> R264FirstBundleRoot nameEq keyEq owner core bundle
r264ReadFirstBundleRoot nameEq keyEq aligned ordered = case ordered of
  ForcedBundleEnd => R264NoBundleRoot
  ForcedBundleInsert root component edge rest exact _ later => case aligned of
    AlignedStep _ _ _ _ next => R264FirstBundleRead root component
      (r264ReadRegistrationHead nameEq keyEq root Root component edge rest aligned exact)
      (r247FirstForcedRelease ordered exact) later (r264ReadBundle nameEq keyEq next later)
  ForcedBundleRetire _ _ _ _ missing _ _ _ _ => void (uninhabited missing)
  ForcedBundleRemove _ _ _ _ missing _ _ _ _ => void (uninhabited missing)
