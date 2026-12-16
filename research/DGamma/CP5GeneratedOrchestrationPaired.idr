module DGamma.CP5GeneratedOrchestrationPaired

import DGamma.Calculus
import DGamma.CP3
import public DGamma.CP5GeneratedOrchestrationMatched
import Decidable.Equality

%default total
%unbound_implicits off

||| Order-free A9 (Thm. 73(2), lines 2306–2307, 2354–2363): pair actual
||| generated Retire/Remove occurrences bijectively by kind and exact current
||| generation under the accepted registration bijection. The ordinal inverse
||| laws still preserve multiplicity, but matched controls need not occur in
||| the same relative order. Birth correspondence and external inputs are
||| not changed.
public export
record GeneratedOrchestrationPaired
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name)
  {0 initial, leftFinal, rightFinal : SystemState name key value world error}
  (0 leftTrace : Transitions initial leftFinal)
  (0 rightTrace : Transitions initial rightFinal)
  (renaming : RegistrationGenerationBijection name) where
  constructor MkGeneratedOrchestrationPaired
  0 pairedForward :
    LocatedGeneratedOrchestration name key world error value nameEq leftTrace ->
    LocatedGeneratedOrchestration name key world error value nameEq rightTrace
  0 pairedBackward :
    LocatedGeneratedOrchestration name key world error value nameEq rightTrace ->
    LocatedGeneratedOrchestration name key world error value nameEq leftTrace
  0 pairedForwardKind :
    (occurrence : LocatedGeneratedOrchestration name key world error value nameEq leftTrace) ->
    (generatedRemoval (pairedForward occurrence) = generatedRemoval occurrence)
  0 pairedForwardGeneration :
    (occurrence : LocatedGeneratedOrchestration name key world error value nameEq leftTrace) ->
    (generationForward renaming (generatedCurrent occurrence) = generatedCurrent (pairedForward occurrence))
  0 pairedBackwardKind :
    (occurrence : LocatedGeneratedOrchestration name key world error value nameEq rightTrace) ->
    (generatedRemoval (pairedBackward occurrence) = generatedRemoval occurrence)
  0 pairedBackwardGeneration :
    (occurrence : LocatedGeneratedOrchestration name key world error value nameEq rightTrace) ->
    (generationBackward renaming (generatedCurrent occurrence) = generatedCurrent (pairedBackward occurrence))
  0 pairedLeftInverse :
    (occurrence : LocatedGeneratedOrchestration name key world error value nameEq leftTrace) ->
    (locatedActionOrdinal (generatedOccurrence (pairedBackward (pairedForward occurrence))) =
      locatedActionOrdinal (generatedOccurrence occurrence))
  0 pairedRightInverse :
    (occurrence : LocatedGeneratedOrchestration name key world error value nameEq rightTrace) ->
    (locatedActionOrdinal (generatedOccurrence (pairedForward (pairedBackward occurrence))) =
      locatedActionOrdinal (generatedOccurrence occurrence))

||| Forget only the two order laws of strict A9.
public export
0 generatedOrchestrationForgetOrder :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 nameEq : DecEq name} ->
  {0 initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {0 leftTrace : Transitions initial leftFinal} -> {0 rightTrace : Transitions initial rightFinal} ->
  {0 renaming : RegistrationGenerationBijection name} ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq leftTrace rightTrace renaming) ->
  GeneratedOrchestrationPaired name key world error value nameEq leftTrace rightTrace renaming
generatedOrchestrationForgetOrder matched = MkGeneratedOrchestrationPaired
  (generatedForward matched) (generatedBackward matched)
  (generatedForwardKind matched) (generatedForwardGeneration matched)
  (generatedBackwardKind matched) (generatedBackwardGeneration matched)
  (generatedLeftInverse matched) (generatedRightInverse matched)
