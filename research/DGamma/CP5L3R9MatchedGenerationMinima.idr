module DGamma.CP5L3R9MatchedGenerationMinima

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R8A9EarliestRetire
import DGamma.CP5L3R9FirstPacketBound
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5L3R9GenerationMinimum
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Both chosen minima are independently authenticated native retirements.
||| A9 identifies the image by kind, generation, and exact physical ordinal;
||| it does not identify dependent proof tokens or parent callback positions.
export
0 l3r9MatchedGenerationMinima :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  {mapping : RegistrationGenerationBijection name} ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right mapping) ->
  {leftStamp, rightStamp : RegistrationGeneration name} ->
  (0 stampPair : generationForward mapping leftStamp = rightStamp) ->
  (firstL : L3R9GenerationMinimum nameEq left leftStamp) ->
  (firstR : L3R9GenerationMinimum nameEq right rightStamp) ->
  ( generatedRemoval (generatedForward matched (generationMinimumPacket firstL)) = False,
    generatedCurrent (generatedForward matched (generationMinimumPacket firstL)) = rightStamp,
    locatedActionOrdinal (generatedOccurrence (generatedForward matched (generationMinimumPacket firstL))) =
      locatedActionOrdinal (generatedOccurrence (generationMinimumPacket firstR)))
l3r9MatchedGenerationMinima nameEq left right {mapping} matched {leftStamp} {rightStamp} stampPair firstL firstR =
  (imageKind, imageStamp,
    sameNat (locatedActionOrdinal (generatedOccurrence (generatedForward matched (generationMinimumPacket firstL))))
      (locatedActionOrdinal (generatedOccurrence (generationMinimumPacket firstR)))
      (l3r8A9EarliestRetire nameEq matched (generationMinimumPacket firstL) minimumL
        (generationMinimumPacket firstR)
        (trans (generationMinimumStamp firstR)
          (trans (sym stampPair) (sym (cong (generationForward mapping) (generationMinimumStamp firstL)))))
        (generationMinimumKind firstR))
      (replace {p = \earlier => LTE earlier (locatedActionOrdinal (generatedOccurrence (generatedForward matched (generationMinimumPacket firstL))))}
        (sym (generationMinimumPosition firstR)) (l3r9FirstPacketBound nameEq right rightStamp
          (generationRetirementScan firstR) (generatedForward matched (generationMinimumPacket firstL)) imageStamp imageKind)))
  where
    0 imageKind : generatedRemoval (generatedForward matched (generationMinimumPacket firstL)) = False
    imageKind = trans (generatedForwardKind matched (generationMinimumPacket firstL)) (generationMinimumKind firstL)

    0 imageStamp : generatedCurrent (generatedForward matched (generationMinimumPacket firstL)) = rightStamp
    imageStamp = trans (sym (generatedForwardGeneration matched (generationMinimumPacket firstL)))
      (trans (cong (generationForward mapping) (generationMinimumStamp firstL)) stampPair)

    0 minimumL : (other : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      generatedCurrent other = generatedCurrent (generationMinimumPacket firstL) -> generatedRemoval other = False ->
      LTE (locatedActionOrdinal (generatedOccurrence (generationMinimumPacket firstL))) (locatedActionOrdinal (generatedOccurrence other))
    minimumL other same kind =
      replace {p = \earlier => LTE earlier (locatedActionOrdinal (generatedOccurrence other))}
        (sym (generationMinimumPosition firstL)) (l3r9FirstPacketBound nameEq left leftStamp
          (generationRetirementScan firstL) other (trans same (generationMinimumStamp firstL)) kind)

    0 sameNat : (a, b : Nat) -> LTE a b -> LTE b a -> a = b
    sameNat Z Z _ _ = Refl
    sameNat Z (S _) _ (LTESucc _) impossible
    sameNat (S _) Z (LTESucc _) _ impossible
    sameNat (S a) (S b) (LTESucc ab) (LTESucc ba) = cong S (sameNat a b ab ba)
