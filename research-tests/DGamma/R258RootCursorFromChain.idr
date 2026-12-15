module DGamma.R258RootCursorFromChain

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Package evidence on exactly the supplied finite replay endpoint. Raw
||| uniqueness is transported from the original tape, not accepted on target.
public export
0 r258RootCursorFromChain :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, reachedEnd : SystemState name key value world error} -> {source : Transitions initial final} ->
  (target : Transitions initial reachedEnd) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {root : name} -> {component : Component key value world error} -> {originalOrdinal, reachedOrdinal : Nat} ->
  (site : R239MeasuredSite (OInsert root Root component) OInsertTag reachedOrdinal target) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence site)) = originalOrdinal ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component originalOrdinal reachedOrdinal **
    the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (reachedEnd ** target))
r258RootCursorFromChain {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {reachedEnd}
    target bundle chain unique site origin =
  (MkR258RootCursor (MkO19ReachedCursor reachedEnd target bundle
    (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq chain unique) chain)
    site origin (o19FiniteSameExternalInputs nameEq chain) ** Refl)
