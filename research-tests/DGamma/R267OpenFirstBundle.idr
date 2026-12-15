module DGamma.R267OpenFirstBundle

import DGamma.Calculus
import DGamma.CP3
import DGamma.R264BundleReadback
import DGamma.R264FirstBundleRoot
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the exact first checked birth and the already pointed suffix.
||| No arbitrary prior-root history is introduced at the boundary.
public export
0 r267OpenFirstBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, end : SystemState name key value world error} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary end} ->
  R264FirstBundleRoot nameEq keyEq owner core bundle -> R264BundleReadback nameEq keyEq owner core [] bundle
r267OpenFirstBundle R264NoBundleRoot = R264BundleDone
r267OpenFirstBundle (R264FirstBundleRead root component row release _ later) =
  R264BundleBirth root component row (KeyReleased release) later
