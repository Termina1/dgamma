module DGamma.R267MappedCell

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| A mapped cell of the actual finite history, pinned to a particular
||| local occurrence in the original split. Tag, origin coordinate and
||| native pre-state are kept separately from the returned occurrence.
public export
record R267MappedCell
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {segment : Transitions start end} {request : Action name key value world error}
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target)
  (segmentAt : Nat) (local : LocatedActionOccurrence request segment) where
  constructor MkR267MappedCell
  mappedHit : LocatedActionOccurrence request target
  0 mappedOrigin : locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) mappedHit) =
    segmentAt + locatedActionOrdinal local
  0 mappedSourceCut : actionBeforeState (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) mappedHit) =
    actionBeforeState local
  0 mappedTag : transitionTag (locatedTransition mappedHit) = transitionTag (locatedTransition local)
