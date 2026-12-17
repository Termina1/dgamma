module DGamma.R264ReadBundle

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264BundleReadback
import DGamma.R264ReadControlHead
import DGamma.R264ReadRegistrationHead
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the supplied original ordered grammar on an aligned native
||| bundle. Insert changes history; neither form of control changes it.
public export
0 r264ReadBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, boundary, start, final : SystemState name key value world error} ->
  {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start final} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  OrderedForcedRootBundle nameEq owner core prior tape -> R264BundleReadback nameEq keyEq owner core prior tape
r264ReadBundle nameEq keyEq _ ForcedBundleEnd = R264BundleDone
r264ReadBundle nameEq keyEq aligned (ForcedBundleInsert root component edge rest exact reason later) =
  case aligned of
    AlignedStep _ _ _ _ next => R264BundleBirth root component
      (r264ReadRegistrationHead nameEq keyEq root Root component edge rest aligned exact) reason
      (r264ReadBundle nameEq keyEq next later)
r264ReadBundle nameEq keyEq aligned (ForcedBundleRetire root row edge rest member found parent exact later) =
  case aligned of
    AlignedStep _ _ _ _ next => R264BundleControl root LocalRetire member
      (r264ReadControlHead nameEq keyEq edge rest aligned root LocalRetire exact row found parent)
      (r264ReadBundle nameEq keyEq next later)
r264ReadBundle nameEq keyEq aligned (ForcedBundleRemove root row edge rest member found parent exact later) =
  case aligned of
    AlignedStep _ _ _ _ next => R264BundleControl root LocalRemove member
      (r264ReadControlHead nameEq keyEq edge rest aligned root LocalRemove exact row found parent)
      (r264ReadBundle nameEq keyEq next later)
