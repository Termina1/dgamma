module DGamma.R246ForwardBirthReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246BirthReadback
import DGamma.R246TypedForwardReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce a native reached birth from a known original birth. This owns
||| both directions of generation readback and uniqueness at the reached
||| coordinate; an endpoint or target birth is not supplied as an oracle.
public export
0 r246ForwardBirthReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (child : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (original : LocatedActionOccurrence (OInsert child parent component) source) ->
  (reached : LocatedActionOccurrence (OInsert child parent component) target **
    (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
        (locatedRegistrationGeneration original) = locatedRegistrationGeneration reached,
     generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
        (locatedRegistrationGeneration reached) = locatedRegistrationGeneration original,
     transitionTag (locatedTransition reached) = transitionTag (locatedTransition original),
     locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = locatedActionOrdinal original,
     (other : LocatedActionOccurrence (OInsert child parent component) target) ->
       locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) other) = locatedActionOrdinal original ->
       locatedActionOrdinal other = locatedActionOrdinal reached))
r246ForwardBirthReadback chain unique child parent component original =
  case r246TypedForwardReadback chain original of
    (reached ** (origin, tag, reachedUnique)) =>
      case r246BirthReadback chain unique child parent component original reached of
        (forward, backward) => (reached ** (forward, backward, tag, origin, reachedUnique))
