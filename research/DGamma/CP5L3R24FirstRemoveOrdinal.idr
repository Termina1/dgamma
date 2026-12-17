module DGamma.CP5L3R24FirstRemoveOrdinal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23FirstStampedRemove
import Decidable.Equality

%default total
%unbound_implicits off

||| Absolute scan coordinate of the removal, not a rescan of raw actions.
public export
0 l3r24FirstRemoveOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
  {site : Nat} -> {live : GenerationEnvironment name} ->
  {first, finalState : SystemState name key value world error} ->
  {rest : Transitions first finalState} ->
  L3R23FirstStampedRemove nameEq child stamp site live rest -> Nat
l3r24FirstRemoveOrdinal {site} (L3R23RemoveHere _ _ _ _) = site
l3r24FirstRemoveOrdinal (L3R23RemoveLater _ _ _ _ later) = l3r24FirstRemoveOrdinal later
