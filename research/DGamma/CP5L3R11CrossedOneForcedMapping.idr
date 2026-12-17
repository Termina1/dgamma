module DGamma.CP5L3R11CrossedOneForcedMapping

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R11CrossedRegistrationLive
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the original 1 row from each side, any supplied current renaming must
||| use its mapped arm. This gives a stamp and lookup, not component equality.
public export
0 l3r11CrossedOneForcedMapping : (sideL, sideR : Bool) ->
  {mapping : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) mapping
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) mapping
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) registered) ->
  ( lookupCurrentGeneration @{the (DecEq Nat) %search}
      (renameForward (currentNameBijection current) 1) (rightFinalGenerations registered) =
        Just (generationForward mapping (MkRegistrationGeneration 1 2)),
    lookupCurrentGeneration @{the (DecEq Nat) %search}
      (renameBackward (currentNameBijection current) 1) (leftFinalGenerations registered) =
        Just (generationBackward mapping (MkRegistrationGeneration 1 2)))
l3r11CrossedOneForcedMapping sideL sideR registered current =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) =>
      ( case leftCurrentGenerationMapped current 1 (MkRegistrationGeneration 1 2)
          (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) liveL) of
          Left excluded => void (l3r11CrossedOneNotVestigial sideL excluded)
          Right (stamp ** (exact, found)) => trans found (cong Just (sym exact)),
        case rightCurrentGenerationMapped current 1 (MkRegistrationGeneration 1 2)
          (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) liveR) of
          Left excluded => void (l3r11CrossedOneNotVestigial sideR excluded)
          Right (stamp ** (exact, found)) => trans found (cong Just (sym exact)))
