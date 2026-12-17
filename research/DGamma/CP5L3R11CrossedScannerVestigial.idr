module DGamma.CP5L3R11CrossedScannerVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedExactDiscardRoster
import DGamma.CP5L3R11CrossedInertVestigial
import DGamma.CP5L3R11CrossedRegistrationLive
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For a supplied accepted registration tree, actors 2 and 3 genuinely
||| admit the vestigial alternative on both original endpoints. The live and
||| discard proofs come from that very tree, not caller stamp equalities.
public export
0 l3r11CrossedScannerVestigial : (sideL, sideR : Bool) ->
  {mapping : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) mapping
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (third : Bool) ->
  ( VestigialEndpointGeneration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (leftFinalGenerations registered) (leftDeletedGenerations registered)
      (if third then 3 else 2) (DPair.fst (l3r7FixtureReach sideL)),
    VestigialEndpointGeneration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (rightFinalGenerations registered) (rightDeletedGenerations registered)
      (if third then 3 else 2) (DPair.fst (l3r7FixtureReach sideR)))
l3r11CrossedScannerVestigial sideL sideR {mapping} registered False =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) => case l3r11CrossedExactDiscardRoster sideL sideR mapping
      (generationTraceCorrespondence registered) (MkRegistrationGeneration 2 4) of
      ((_, addL), (_, addR)) =>
        ( l3r11CrossedInertVestigial sideL False
            {currents = leftFinalGenerations registered} {discarded = leftDeletedGenerations registered}
            (MkRegistrationGeneration 2 4) (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) liveL)
            (addL (There (There Here))),
          l3r11CrossedInertVestigial sideR False
            {currents = rightFinalGenerations registered} {discarded = rightDeletedGenerations registered}
            (MkRegistrationGeneration 2 4) (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) liveR)
            (addR (There (There Here))))

l3r11CrossedScannerVestigial sideL sideR {mapping} registered True =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) => case l3r11CrossedExactDiscardRoster sideL sideR mapping
      (generationTraceCorrespondence registered) (MkRegistrationGeneration 3 8) of
      ((_, addL), (_, addR)) =>
        ( l3r11CrossedInertVestigial sideL True
            {currents = leftFinalGenerations registered} {discarded = leftDeletedGenerations registered}
            (MkRegistrationGeneration 3 8) (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 3) liveL)
            (addL (Here)),
          l3r11CrossedInertVestigial sideR True
            {currents = rightFinalGenerations registered} {discarded = rightDeletedGenerations registered}
            (MkRegistrationGeneration 3 8) (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 3) liveR)
            (addR (Here)))
