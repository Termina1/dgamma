module DGamma.CP5L3R37FreshAtNativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked insertion at the governing dictionaries from the
||| tape's original alignment. The post-birth cell and suffix are derived.
public export
0 l3r37FreshAtNativeBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {child, parent : name} -> {component : Component key value world error} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  (lookupFiber @{nameEq} child (registry (registrationAfter birth)) = Just (freshFiber component (ChildOf parent)),
   AlignedTransitions name key world error value nameEq keyEq (afterRegistration birth))
l3r37FreshAtNativeBirth {name} {key} {world} {error} {value} {nameEq} {keyEq} {child} {parent} {component}
    aligned (MkLocatedGeneratedRegistration before afterState prior edge rest action split) =
  case alignedAppendSplit prior (MoreTransitions edge rest)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
      (_, AlignedStep _ tag checked _ alignedTail) =>
        (oInsertResultLookup nameEq keyEq child (ChildOf parent) component before afterState tag
          (checkedActionProjects nameEq keyEq (OInsert child (ChildOf parent) component) before afterState tag
            (replace {p = \act => checkedApplyAction @{nameEq} @{keyEq} act before = Just (tag, afterState)} action checked)),
         alignedTail)
