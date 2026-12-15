module DGamma.R266ReleaseStamps

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual scanner observations at the matching source and target
||| pre-Remove cuts, related in both directions by this chain's birth map.
public export
record R266ReleaseStamps
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {owner : name} {core : Transitions first boundary} {component : Component key value world error}
  {release : AttachedRelease name key world error value nameEq owner core component}
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} {coreStartAt : Nat}
  (observed : R266ReleaseOccurrence release chain coreStartAt) where
  constructor MkR266ReleaseStamps
  oldStamp : RegistrationGeneration name
  newStamp : RegistrationGeneration name
  0 sourceScan : lookupCurrentGeneration @{nameEq} (releasedChild release) (scanFinalLive (scanGenerations nameEq Z []
    (beforeActionOccurrence (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (returnedRemove observed))))) = Just oldStamp
  0 returnedScan : lookupCurrentGeneration @{nameEq} (releasedChild release) (scanFinalLive (scanGenerations nameEq Z []
    (beforeActionOccurrence (returnedRemove observed)))) = Just newStamp
  0 stampForward : generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) oldStamp = newStamp
  0 stampBackward : generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) newStamp = oldStamp
