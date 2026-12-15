module DGamma.CP5L3R32LengthFromR18

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R23PairedBirthsFromLookup
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32ForgetR18Demand
import DGamma.CP5L3R32LocatedGeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| The stronger R18 premise implies the narrow premise on its host. The
||| two stamp readers come from this same supplied CP3 correspondence.
public export
0 l3r32LengthFromR18 :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  L3R18FixedBirthEvidence protocol inputs -> L3R32FixedBirthLengths inputs
l3r32LengthFromR18 {inputs} aligned =
  case l3r23PairedBirthsFromLookup (generatedRegistrationTree inputs) of
    (recoverL, recoverR) => MkL3R32FixedBirthLengths
      (l3r32ForgetR18Demand (exactLeft aligned) (exactRight aligned) recoverL (forwardBirths aligned))
      (l3r32ForgetR18Demand (exactRight aligned) (exactLeft aligned) recoverR (backwardBirths aligned))
