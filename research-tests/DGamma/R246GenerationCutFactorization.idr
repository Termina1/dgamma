module DGamma.R246GenerationCutFactorization

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Generation maps cross the actual append cut in opposite directions.
||| State both equations pointwise, without extensionality, identifying
||| bijection records, or asserting unchanged physical birth ordinals.
public export
0 r246GenerationCutFactorization :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, middleEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {middle : Transitions initial middleEnd} -> {target : Transitions initial targetEnd} ->
  (first : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source middle) ->
  (second : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq middle target) ->
  ((stamp : RegistrationGeneration name) ->
    generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (o19AppendFinite first second))) stamp =
      generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence second))
        (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence first)) stamp),
   (stamp : RegistrationGeneration name) ->
    generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (o19AppendFinite first second))) stamp =
      generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence first))
        (generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence second)) stamp))
r246GenerationCutFactorization FiniteAdjacentSwapDone second = (\_ => Refl, \_ => Refl)
r246GenerationCutFactorization (FiniteAdjacentSwapStep _ _ _ _ _ _ _ node _ rest) second =
  case r246GenerationCutFactorization rest second of
    (forward, backward) =>
      (\stamp => forward (generationForward (replayGenerationRenaming (swappedOccurrenceCorrespondence node)) stamp),
       \stamp => cong (generationBackward (replayGenerationRenaming (swappedOccurrenceCorrespondence node))) (backward stamp))
