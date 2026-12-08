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

||| Form the fact for an actual aligned root insertion, not for an edge
||| selected by matching the root name or by comparing dictionary proofs.
export
0 alignedRootBirthFact : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, before, after : SystemState name key value world error} ->
  (past : Transitions initial before) -> (actor : name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert actor Root component) before = Just (tag, after)) ->
  (0 barrier : ProductionBirthBarrier ne ke component past) ->
  RootBirthAtCut ne ke past (Fired ne ke (OInsert actor Root component) tag checked)
alignedRootBirthFact ne ke {before} {after} past actor component tag checked barrier root comp same =
  case same of
    Refl => case nativeProductionRootGuard ne ke actor component before after tag checked of
      (free, absent) => (free, absent, barrier)
