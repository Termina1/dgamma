module DGamma.R259SeedRootCursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259SeedRootCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {root : name} -> {component : Component key value world error} -> {position : Nat} ->
  R239MeasuredSite (OInsert root Root component) OInsertTag position source ->
  R258RootCursor name key world error value protocol nameEq keyEq source root component position position
r259SeedRootCursor {final} protocol nameEq keyEq source bundle unique site =
  MkR258RootCursor (MkO19ReachedCursor final source bundle unique FiniteAdjacentSwapDone) site
    (actualOrdinal site) (o19FiniteSameExternalInputs {protocol} {keyEq} nameEq FiniteAdjacentSwapDone)
