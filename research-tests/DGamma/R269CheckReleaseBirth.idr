module DGamma.R269CheckReleaseBirth

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R247LocatedRootPhase
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R268NativeCut
import DGamma.R269CheckPartitionGuard
import DGamma.R269PartitionGuard
import DGamma.R269ReleaseBirthGuards
import DGamma.R269ReleaseBlocksMappedRoot
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| Produce both actual cut guards and the localized release guard. The
||| target alignment supplies the successful birth rather than replaying it.
public export
0 r269CheckReleaseBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreAt : Nat} ->
  {observed : R266ReleaseOccurrence release chain coreAt} -> R266ReturnedRelease observed ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq target ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) -> {at, width : Nat} ->
  (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (partition : R269ReleasePartition before afterRoot ownerRead (returnedRemove observed)
    (coreAt + locatedActionOrdinal (releaseOccurrence release))) -> R269ReleaseBirthGuards observed birth partition
r269CheckReleaseBirth {nameEq} {keyEq} {root} {component} returned bundle unique birth before afterRoot ownerRead partition =
  case r247LocatedRootPhase nameEq keyEq root component (replayAligned bundle) birth of
    (_, available, _) => MkR269ReleaseBirthGuards
      (r269CheckPartitionGuard returned (replayAligned bundle) before afterRoot ownerRead partition)
      (r269ReleaseBlocksMappedRoot returned bundle unique birth) available
