module DGamma.L2R21Grammar

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The lane's owned lifecycle core embeds without moving a single native edge.
public export
0 productionCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {core : Transitions first last} ->
  {nameEq : DecEq name} -> {actor : name} ->
  ActorLifecycleOnlyExtended nameEq actor core -> ActorLifecycleCore nameEq actor core
productionCore ExtendedLifecycleEnd = CoreLifecycleEnd
productionCore (ExtendedLifecycleStep step rest life owner later) =
  CoreLifecycleStep step rest life owner (productionCore later)
productionCore (ExtendedYieldedRegistrationStep step rest actual later) =
  CoreYieldedRegistrationStep step rest actual (productionCore later)
productionCore (ExtendedChildRetireStep step rest child fiber found parent actual later) =
  CoreChildRetireStep step rest child fiber found parent actual (productionCore later)
productionCore (ExtendedChildRemoveStep step rest child fiber found parent actual later) =
  CoreChildRemoveStep step rest child fiber found parent actual (productionCore later)
