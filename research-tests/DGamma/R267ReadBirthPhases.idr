module DGamma.R267ReadBirthPhases

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246BirthReadback
import DGamma.R247LocatedRootPhase
import DGamma.R267BirthPhases
import DGamma.R267ReadRootAt
import DGamma.R267ScanAtBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the source and reached Insert independently, then identify
||| their actual post-insert scanner stamps through the sealed map.
public export
0 r267ReadBirthPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (root : name) -> (component : Component key value world error) ->
  (hit : LocatedActionOccurrence (OInsert root Root component) target) -> R267BirthPhases chain hit
r267ReadBirthPhases {nameEq} {keyEq} chain oldBundle newBundle unique root component hit =
  case r247LocatedRootPhase nameEq keyEq root component (replayAligned newBundle) hit of
    (_, guard, _) => case r246BirthReadback chain unique root Root component
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) hit of
      (forward, backward) => MkR267BirthPhases
        (r267ReadRootAt nameEq keyEq root component (replayAligned oldBundle)
          (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
        (r267ReadRootAt nameEq keyEq root component (replayAligned newBundle) hit) guard
        (r267ScanAtBirth nameEq root (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
        (r267ScanAtBirth nameEq root hit) forward backward
