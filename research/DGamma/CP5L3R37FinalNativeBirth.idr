module DGamma.CP5L3R37FinalNativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R27FinalCellFromLocatedBirth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the immutable fields at the final cell of the actual birth.
||| The parent statement is unilateral; no peer parent relation is hidden.
public export
0 l3r37FinalNativeBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {last : Nat} -> {live : GenerationEnvironment name} ->
  {child, parent : name} -> {component : Component key value world error} ->
  GenerationTraceScan nameEq Z [] tape last live ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  lookupCurrentGeneration @{nameEq} child live = Just (registrationGeneration birth) ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry end) = Just cell,
     fiberComponent cell = component, fiberParent cell = ChildOf parent))
l3r37FinalNativeBirth scanned aligned
  (MkLocatedGeneratedRegistration before afterState prior edge rest birthAction split) current =
    l3r27FinalCellFromLocatedBirth scanned aligned
      (MkLocatedActionOccurrence before afterState prior edge rest birthAction split) Refl current
