module DGamma.CP5L3R34InstallBirthDemands

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import Decidable.Equality

%default total
%unbound_implicits off

||| Reindex two already served literal identity demands at the accepted
||| CP3 input. Keep its exact original tapes and both discard indices.
public export
0 l3r34InstallBirthDemands :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (left : L3R15Cursor nameEq keyEq opsL endL) ->
  (right : L3R15Cursor nameEq keyEq opsR endR) ->
  (0 exactLeft : (the (first : SystemState Nat Void (const Unit) Unit Void ** Transitions first endL)
    (cutState left ** cutTape left)) = (firstL ** tapeL)) ->
  (0 exactRight : (the (first : SystemState Nat Void (const Unit) Unit Void ** Transitions first endR)
    (cutState right ** cutTape right)) = (firstR ** tapeR)) ->
  {rowsL, rowsR : GenerationEnvironment Nat} ->
  (0 liveL : leftFinalGenerations (generatedRegistrationTree inputs) = rowsL) ->
  (0 liveR : rightFinalGenerations (generatedRegistrationTree inputs) = rowsR) ->
  (0 rawId : currentNameBijection (endpointRenaming inputs) = identityNameBijection) ->
  (0 forward : L3R18ResidentBirthDemand protocol left right rowsL rowsR
    (leftDeletedGenerations (generatedRegistrationTree inputs)) id) ->
  (0 backward : L3R18ResidentBirthDemand protocol right left rowsR rowsL
    (rightDeletedGenerations (generatedRegistrationTree inputs)) id) ->
  L3R18FixedBirthEvidence protocol inputs
l3r34InstallBirthDemands {opsL} {opsR} inputs left right exactLeft exactRight liveL liveR rawId forward backward =
  MkL3R18FixedBirthEvidence opsL opsR left right exactLeft exactRight
    (rewrite liveL in rewrite liveR in rewrite rawId in forward)
    (rewrite liveR in rewrite liveL in rewrite rawId in backward)
