module DGamma.R273BundleRootAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Every native edge of the ordered forced suffix is a root input, with
||| actual source-row evidence for controls. A child gap cannot be hidden
||| by accepting a later insertion's key reason.
public export
0 r273BundleRootAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} -> {roots : List name} ->
  {first, coreEnd, start, end, before, after : SystemState name key value world error} ->
  {core : Transitions first coreEnd} -> {tape : Transitions start end} -> {edge : Transition before after} ->
  OrderedForcedRootBundle nameEq owner core roots tape -> OccursIn edge tape -> RootOrchestrationStep nameEq edge
r273BundleRootAt ForcedBundleEnd inside = void (noOccurrenceInEmpty inside)
r273BundleRootAt (ForcedBundleInsert _ _ _ _ label _ _) OccursHere = RootInsertStep label
r273BundleRootAt (ForcedBundleInsert _ _ _ _ _ _ tail) (OccursLater inside) = r273BundleRootAt tail inside
r273BundleRootAt (ForcedBundleRetire _ fiber _ _ _ found parent label _) OccursHere = RootRetireStep fiber found parent label
r273BundleRootAt (ForcedBundleRetire _ _ _ _ _ _ _ _ tail) (OccursLater inside) = r273BundleRootAt tail inside
r273BundleRootAt (ForcedBundleRemove _ fiber _ _ _ found parent label _) OccursHere = RootRemoveStep fiber found parent label
r273BundleRootAt (ForcedBundleRemove _ _ _ _ _ _ _ _ tail) (OccursLater inside) = r273BundleRootAt tail inside
