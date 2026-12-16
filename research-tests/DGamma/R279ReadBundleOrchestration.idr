module DGamma.R279ReadBundleOrchestration

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264BundleReadback
import DGamma.R279BundleOrchestrationCell

%default total
%unbound_implicits off

||| Follow the exact membership into the checked ordered bundle: only a
||| prior native Insert extends its roster; control preserves the roster.
public export
0 r279ReadBundleOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {coreStart, coreEnd, first, before, afterState, last : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} -> {tail : Transitions first last} -> {edge : Transition before afterState} ->
  (prior : List name) -> R264BundleReadback nameEq keyEq owner core prior tail -> OccursIn edge tail ->
  R279BundleOrchestrationCell nameEq keyEq owner core edge
r279ReadBundleOrchestration prior (R264BundleBirth root component row reason _) OccursHere =
  R279BundleRootBirth prior root component row reason
r279ReadBundleOrchestration prior (R264BundleControl root control member row _) OccursHere =
  R279BundleRootControl prior root control member row
r279ReadBundleOrchestration prior (R264BundleBirth root _ _ _ later) (OccursLater there) =
  r279ReadBundleOrchestration (root :: prior) later there
r279ReadBundleOrchestration prior (R264BundleControl _ _ _ _ later) (OccursLater there) =
  r279ReadBundleOrchestration prior later there
