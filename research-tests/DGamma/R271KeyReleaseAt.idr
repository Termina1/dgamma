module DGamma.R271KeyReleaseAt

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R268NativeCut
import DGamma.R269ReleaseBirthGuards
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| The release selected in this source reason, followed to the exact
||| replay tape and checked against this particular mapped target birth.
||| It may be crossed; the partition itself does not prove a target core.
public export
record R271KeyReleaseAt
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target}
  {owner, root : name} {core : Transitions first bound} {component : Component key value world error}
  (release : AttachedRelease name key world error value nameEq owner core component) (coreAt : Nat)
  {at, width : Nat} (before : R268NativeCut target at) (afterRoot : R268NativeCut target (S at))
  (ownerRead : R268NativeCut (cutBack afterRoot) width)
  (birth : LocatedActionOccurrence (OInsert root Root component) target) where
  constructor MkR271KeyReleaseAt
  releaseImage : R266ReleaseOccurrence release chain coreAt
  0 releaseReadback : R266ReturnedRelease releaseImage
  releasePlacement : R269ReleasePartition before afterRoot ownerRead (returnedRemove releaseImage)
    (coreAt + locatedActionOrdinal (releaseOccurrence release))
  0 releaseCutGuards : R269ReleaseBirthGuards releaseImage birth releasePlacement
  0 releaseBeforeBirth : LT (locatedActionOrdinal (returnedRemove releaseImage)) (locatedActionOrdinal birth)
