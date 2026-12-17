module DGamma.R266ReadReturnedRelease

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R246ReadBackControl
import DGamma.R247ReadControlPhase
import DGamma.R266ReadReleaseStamps
import DGamma.R266ReleaseMetadata
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import Decidable.Equality

%default total
%unbound_implicits off

||| Invert the actual checked returned Remove. Its retired, inactive and
||| childless phase is not transported from the source; only immutable
||| metadata crosses the linked-generation correspondence.
public export
0 r266ReadReturnedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreStartAt : Nat} ->
  (observed : R266ReleaseOccurrence release chain coreStartAt) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source -> R266ReturnedRelease observed
r266ReadReturnedRelease {protocol} {nameEq} {keyEq} {release} {chain} observed oldBundle reachedBundle unique =
  checkRows (r246ReadBackControl protocol nameEq keyEq chain oldBundle reachedBundle unique
    (releasedChild release) LocalRemove (returnedRemove observed))
  where
    0 checkRows : (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
      (releasedChild release) (returnedRemove observed)) -> R266ReturnedRelease observed
    checkRows rows = case r266ReleaseMetadata observed rows of
      (parent, shared) => MkR266ReturnedRelease rows (r266ReadReleaseStamps observed oldBundle reachedBundle unique rows)
        (r247ReadControlPhase nameEq keyEq (replayAligned reachedBundle) (releasedChild release) LocalRemove
          (returnedRemove observed) (controlNewRow rows) (controlNewFound rows)) parent shared (rootDeclares release)
