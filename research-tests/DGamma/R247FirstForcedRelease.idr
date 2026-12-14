module DGamma.R247FirstForcedRelease

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| At empty local history the native head root cannot use the barrier
||| constructor. Return its actual original child removal and shared key.
public export
0 r247FirstForcedRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner, root : name} ->
  {first, cut, next, end : SystemState name key value world error} ->
  {core : Transitions first cut} -> {component : Component key value world error} ->
  {edge : Transition cut next} -> {rest : Transitions next end} ->
  OrderedForcedRootBundle nameEq owner core [] (MoreTransitions edge rest) ->
  transitionAction edge = OInsert root Root component ->
  AttachedRelease name key world error value nameEq owner core component
r247FirstForcedRelease (ForcedBundleInsert _ _ _ _ inserted reason _) actual =
  case trans (sym inserted) actual of
    Refl => keyOnly reason
  where
    0 keyOnly : AttachedReason nameEq owner core [] component ->
      AttachedRelease name key world error value nameEq owner core component
    keyOnly (KeyReleased release) = release
    keyOnly (EarlierForcedRoot absent) = void (uninhabited absent)
r247FirstForcedRelease (ForcedBundleRetire _ _ _ _ absent _ _ _ _) actual = void (uninhabited absent)
r247FirstForcedRelease (ForcedBundleRemove _ _ _ _ absent _ _ _ _) actual = void (uninhabited absent)
