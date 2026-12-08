module DGamma.L2R32RouteBirths

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32ProductionCut
import DGamma.L2R32NativeBarriers
import DGamma.L2R32PhysicalCuts
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reader dictionaries for the fields are the checked route's writers.
public export
0 RootBirthAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, before, after : SystemState name key value world error} ->
  Transitions initial before -> Transition before after -> Type
RootBirthAtCut {name} {key} {world} {error} {value} ne ke {before} past edge =
  (root : name) -> (comp : Component key value world error) ->
  transitionAction edge = OInsert root Root comp ->
  (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before = True,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing,
   ProductionBirthBarrier ne ke comp past)
