module DGamma.R246FiniteRootForward

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the native per-node *root* generation equation through the whole
||| sealed append. The source stamp is at the mapped occurrence, not at an
||| assumed unchanged physical ordinal.
public export
0 r246FiniteRootForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) ->
  generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    (locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) birth)) =
  locatedRegistrationGeneration birth
r246FiniteRootForward FiniteAdjacentSwapDone birth = Refl
r246FiniteRootForward (FiniteAdjacentSwapStep _ _ _ _ _ _ _ node _ rest) birth =
  trans (cong (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence rest)))
    (operationalRootOrdinalPreserved (swappedOccurrenceFold node)
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) birth)))
    (r246FiniteRootForward rest birth)
