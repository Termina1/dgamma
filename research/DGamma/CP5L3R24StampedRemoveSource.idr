module DGamma.CP5L3R24StampedRemoveSource

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23FirstStampedRemove
import Decidable.Equality

%default total
%unbound_implicits off

||| Both constructors of the first-removal witness authenticate the exact
||| stamp at their own source, including the source of each skipped edge.
public export
0 l3r24StampedRemoveSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
  {site : Nat} -> {live : GenerationEnvironment name} ->
  {first, finalState : SystemState name key value world error} ->
  {rest : Transitions first finalState} ->
  L3R23FirstStampedRemove nameEq child stamp site live rest ->
  lookupCurrentGeneration @{nameEq} child live = Just stamp
l3r24StampedRemoveSource (L3R23RemoveHere _ _ exact _) = exact
l3r24StampedRemoveSource (L3R23RemoveLater _ _ exact _ _) = exact
