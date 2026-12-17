module DGamma.CP5L3R18CrossedIdentityBirthEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R11CrossedScannerVestigial
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R18CrossedIdentityBirthDemand
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Positive control for A on the genuine identity CP3 inputs; the new
||| evidence is bilateral at every demanded row on these two full tapes.
||| Identity history does NOT satisfy A9 here (R16); this is not a positive
||| instance of all premises of the strengthened O21 obligation.
public export
0 l3r18CrossedIdentityBirthEvidence : (sideL, sideR : Bool) ->
  L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst (l3r16CrossedIdentityInputs sideL sideR))
l3r18CrossedIdentityBirthEvidence sideL sideR = observed (l3r16CrossedIdentityInputs sideL sideR)
  where
    0 observed :
      (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
        (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
         currentNameBijection (endpointRenaming inputs) = identityNameBijection))) ->
      L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst seen)
    observed (inputs ** (_, fixed)) = case l3r11CrossedRegistrationLive sideL sideR (generatedRegistrationTree inputs) of
      (liveL, liveR) => case l3r11CrossedScannerVestigial sideL sideR (generatedRegistrationTree inputs) False of
        (twoL, twoR) => case l3r11CrossedScannerVestigial sideL sideR (generatedRegistrationTree inputs) True of
          (threeL, threeR) => MkL3R18FixedBirthEvidence _ _ (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR)
            Refl Refl
            (replace {p = \raw => L3R18ResidentBirthDemand l3r14CrossedProtocol
              (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR)
              (leftFinalGenerations (generatedRegistrationTree inputs))
              (rightFinalGenerations (generatedRegistrationTree inputs))
              (leftDeletedGenerations (generatedRegistrationTree inputs)) (renameForward raw)}
              (sym fixed) (l3r18CrossedIdentityBirthDemand sideL sideR liveL liveR twoL threeL))
            (replace {p = \raw => L3R18ResidentBirthDemand l3r14CrossedProtocol
              (l3r15FixtureCursor sideR) (l3r15FixtureCursor sideL)
              (rightFinalGenerations (generatedRegistrationTree inputs))
              (leftFinalGenerations (generatedRegistrationTree inputs))
              (rightDeletedGenerations (generatedRegistrationTree inputs)) (renameBackward raw)}
              (sym fixed) (l3r18CrossedIdentityBirthDemand sideR sideL liveR liveL twoR threeR))
