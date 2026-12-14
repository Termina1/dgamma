module DGamma.CP5L3R8A9EarliestRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.Metatheory
import Control.Relation
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A9 transports a minimum physical retirement of one generation to a
||| minimum on the other tape. This is not a claim that two arbitrary
||| choices of discipline-forced retirement are inverse images.
export
0 l3r8A9EarliestRetire :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  {mapping : RegistrationGenerationBijection name} ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right mapping) ->
  (firstL : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  (0 minimal : (other : LocatedGeneratedOrchestration name key world error value nameEq left) ->
    generatedCurrent other = generatedCurrent firstL -> generatedRemoval other = False ->
    LTE (locatedActionOrdinal (generatedOccurrence firstL)) (locatedActionOrdinal (generatedOccurrence other))) ->
  (otherR : LocatedGeneratedOrchestration name key world error value nameEq right) ->
  (0 paired : generatedCurrent otherR = generationForward mapping (generatedCurrent firstL)) ->
  (0 isRetire : generatedRemoval otherR = False) ->
  LTE (locatedActionOrdinal (generatedOccurrence (generatedForward matched firstL))) (locatedActionOrdinal (generatedOccurrence otherR))
l3r8A9EarliestRetire nameEq {mapping} matched firstL minimal otherR paired isRetire =
  notLTImpliesGTE (\wrong => succNotLTEpred (transitive (replace
    {p = LT (locatedActionOrdinal (generatedOccurrence (generatedBackward matched otherR)))}
    (generatedLeftInverse matched firstL) (generatedOrderReflected matched otherR (generatedForward matched firstL) wrong))
    (minimal (generatedBackward matched otherR)
      (trans (sym (generatedBackwardGeneration matched otherR))
        (trans (cong (generationBackward mapping) paired) (generationLeftInverse mapping (generatedCurrent firstL))))
      (trans (generatedBackwardKind matched otherR) isRetire))))
