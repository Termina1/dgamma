module DGamma.CP5L3R16CrossedTargetFixesOne

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R11ObserveOrdinaryComponents
import DGamma.CP5L3R16CrossedProgramLength
import DGamma.CP5L3R16ExpectedInactive
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any successful exact endpoint map, even with no history/coupling
||| requirement, must fix actor 1. Its genuine non-vestigial row can only
||| be ordinarily related to the unique present program of length two.
public export
0 l3r16CrossedTargetFixesOne : (sideL, sideR : Bool) ->
  {historical : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (raw : NameBijection Nat) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) registered raw -> renameForward raw 1 = 1
l3r16CrossedTargetFixesOne sideL sideR registered raw target =
  case endpointFiberDisposition (controlsModuloVestigial target 1) of
    Left regular => uniqueTwo (renameForward raw 1)
      (trans (sym (l3r16CrossedProgramLength sideR (renameForward raw 1)))
        (trans (sym (l3r11ObserveOrdinaryComponents (\component => length (componentProgram component)) regular))
          (l3r16CrossedProgramLength sideL 1)))
    Right (Left (omitted, _)) => void (l3r11CrossedOneNotVestigial sideL omitted)
    Right (Right (Left (absent, _))) => case trans
      (sym (cong (map (\fiber => length (componentProgram (fiberComponent fiber)))) absent))
      (l3r16CrossedProgramLength sideL 1) of Refl impossible
    Right (Right (Right (omitted, _))) => void (l3r11CrossedOneNotVestigial sideL omitted)
  where
    0 uniqueTwo : (actor : Nat) ->
      map (\shape => length (componentProgram (fst shape))) (l3r16ExpectedInactive actor) = Just 2 -> actor = 1
    uniqueTwo Z exact = case exact of Refl impossible
    uniqueTwo (S Z) _ = Refl
    uniqueTwo (S (S Z)) exact = case exact of Refl impossible
    uniqueTwo (S (S (S Z))) exact = case exact of Refl impossible
    uniqueTwo (S (S (S (S _)))) exact = case exact of Refl impossible
