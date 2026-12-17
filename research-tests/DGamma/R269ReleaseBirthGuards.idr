module DGamma.R269ReleaseBirthGuards

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R268NativeCut
import DGamma.R269PartitionGuard
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| Distinguish the blocked pre-Remove cut from the actually successful
||| Insert cut; this is not a last-release or earliest-placement theorem.
public export
record R269ReleaseBirthGuards
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {owner, root : name} {core : Transitions first bound} {component : Component key value world error}
  {release : AttachedRelease name key world error value nameEq owner core component}
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} {coreAt : Nat}
  {at, width : Nat} {before : R268NativeCut target at} {afterRoot : R268NativeCut target (S at)}
  {ownerRead : R268NativeCut (cutBack afterRoot) width}
  (observed : R266ReleaseOccurrence release chain coreAt)
  (birth : LocatedActionOccurrence (OInsert root Root component) target)
  (partition : R269ReleasePartition before afterRoot ownerRead (returnedRemove observed)
    (coreAt + locatedActionOrdinal (releaseOccurrence release))) where
  constructor MkR269ReleaseBirthGuards
  0 guardAtLocalRelease : R269PartitionGuard {keyEq} release partition
  0 blockedBeforeRelease : provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
    (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (returnedRemove observed)))) = False
  0 unblockedAtBirth : provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
    (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState birth))) = True
