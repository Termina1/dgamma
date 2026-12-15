module DGamma.R266ReadReleaseStamps

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R246ControlScannerBilateral
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReleaseStamps
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the two checked generation lookups at the selected control;
||| neither stamp is a source/target premise of the release consumer.
public export
0 r266ReadReleaseStamps : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreStartAt : Nat} ->
  (observed : R266ReleaseOccurrence release chain coreStartAt) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
    (releasedChild release) (returnedRemove observed) -> R266ReleaseStamps observed
r266ReadReleaseStamps {protocol} {nameEq} {keyEq} {release} {chain} observed oldBundle newBundle unique rows =
  case r246ControlScannerBilateral protocol nameEq keyEq chain oldBundle newBundle unique
    (releasedChild release) (returnedRemove observed) rows of
      (previous ** reached ** (oldScan, newScan, forward, backward)) =>
        MkR266ReleaseStamps previous reached oldScan newScan forward backward
