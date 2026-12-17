module DGamma.R266ReleaseOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| A returned Remove whose sealed origin is this exact original release,
||| including the actual pre-state of the source occurrence on the core.
public export
record R266ReleaseOccurrence
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {owner : name} {core : Transitions first boundary} {component : Component key value world error}
  (release : AttachedRelease name key world error value nameEq owner core component)
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target)
  (coreStartAt : Nat) where
  constructor MkR266ReleaseOccurrence
  returnedRemove : LocatedActionOccurrence (ORemove (releasedChild release)) target
  0 originalRemoveAt : locatedActionOrdinal
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) returnedRemove) =
      coreStartAt + locatedActionOrdinal (releaseOccurrence release)
  0 originalRemoveCut : actionBeforeState (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) returnedRemove) =
    actionBeforeState (releaseOccurrence release)
  0 returnedRemoveTag : transitionTag (locatedTransition returnedRemove) = transitionTag (locatedTransition (releaseOccurrence release))
