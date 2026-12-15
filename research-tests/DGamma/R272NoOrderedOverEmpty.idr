module DGamma.R272NoOrderedOverEmpty

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R262NativeWord

%default total
%unbound_implicits off

||| First-cell inversion is independent of which release/key is chosen.
||| A first control or earlier-root reason needs empty-list membership;
||| any first key reason needs an actual cell of the empty core.
public export
0 r272NoOrderedOverEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, bound, start, end : SystemState name key value world error} ->
  {core : Transitions first bound} -> {image : Transitions start end} ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  {rest : List (Action name key value world error, RuleTag)} ->
  R262NativeWord core [] -> R262NativeWord image ((request, tag) :: rest) ->
  Not (OrderedForcedRootBundle nameEq owner core [] image)
r272NoOrderedOverEmpty R262NativeEnd (R262NativeStep _ _ _ _ _)
    (ForcedBundleInsert _ _ _ _ _ (KeyReleased release) _) =
  case o19LocatedOrdinalBound (releaseOccurrence release) of (LTESucc _) impossible
r272NoOrderedOverEmpty R262NativeEnd (R262NativeStep _ _ _ _ _)
    (ForcedBundleInsert _ _ _ _ _ (EarlierForcedRoot member) _) = uninhabited member
r272NoOrderedOverEmpty R262NativeEnd (R262NativeStep _ _ _ _ _)
    (ForcedBundleRetire _ _ _ _ member _ _ _ _) = uninhabited member
r272NoOrderedOverEmpty R262NativeEnd (R262NativeStep _ _ _ _ _)
    (ForcedBundleRemove _ _ _ _ member _ _ _ _) = uninhabited member
