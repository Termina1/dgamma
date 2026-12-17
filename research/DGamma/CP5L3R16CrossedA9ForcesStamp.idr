module DGamma.CP5L3R16CrossedA9ForcesStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R16MiddleControlRow
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Real packets on the left and exhaustive rows on the right suffice to
||| force the A9 image; no equality of transition derivations is required.
public export
0 l3r16CrossedA9ForcesStamp :
  {initial, finalL, finalR : SystemState Nat Void (const Unit) Unit Void} ->
  (nameEq : DecEq Nat) -> (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (mapping : RegistrationGenerationBijection Nat) ->
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) nameEq left right mapping ->
  ({row : (Nat, Bool, RegistrationGeneration Nat)} ->
    Elem row [(11, False, MkRegistrationGeneration 3 8), (12, False, MkRegistrationGeneration 1 2),
              (13, False, MkRegistrationGeneration 2 4)] ->
    (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq left ** l3r13PacketRow packet = row)) ->
  ((packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq right) ->
    Elem (l3r13PacketRow packet) [(11, False, MkRegistrationGeneration 3 8), (12, False, MkRegistrationGeneration 2 4),
                                (13, False, MkRegistrationGeneration 1 2)]) ->
  generationForward mapping (MkRegistrationGeneration 1 2) = MkRegistrationGeneration 2 4
l3r16CrossedA9ForcesStamp nameEq left right mapping paired reify read =
  case reify Here of
    (first ** firstRow) => case reify (There Here) of
      (middle ** middleRow) => case reify (There (There Here)) of
        (last ** lastRow) => trans (cong (generationForward mapping) (sym (cong (snd . snd) middleRow)))
          (trans (generatedForwardGeneration paired middle)
            (cong (snd . snd) (l3r16MiddleControlRow
              (read (generatedForward paired first))
              (read (generatedForward paired middle))
              (read (generatedForward paired last))
              (generatedOrderPreserved paired first middle
                (rewrite cong fst firstRow in rewrite cong fst middleRow in lteReflectsLTE 12 12 Refl))
              (generatedOrderPreserved paired middle last
                (rewrite cong fst middleRow in rewrite cong fst lastRow in lteReflectsLTE 13 13 Refl)))))
