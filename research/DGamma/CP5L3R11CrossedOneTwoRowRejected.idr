module DGamma.CP5L3R11CrossedOneTwoRowRejected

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
import DGamma.CP5L3R11CrossedOneTwoOrdinaryRejected
import DGamma.CP5L3R11CrossedOneTwoPrograms
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For a map sending 1 to 2, the complete original row fails: ordinary
||| control needs equal programs, neither lookup is absent, and the real
||| child excludes the left vestigial packet. This is a target-row test only.
public export
0 l3r11CrossedOneTwoRowRejected : (sideL, sideR : Bool) ->
  {generationMap : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) generationMap
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (mapping : NameBijection Nat) -> (0 image : renameForward mapping 1 = 2) ->
  EndpointFiberRelatedModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) registered mapping 1 -> Void
l3r11CrossedOneTwoRowRejected sideL sideR registered mapping image (MkEndpointFiberRelatedModuloVestigial disposition) =
  case disposition of
    Left regular => l3r11CrossedOneTwoOrdinaryRejected sideL sideR mapping
      (replace {p = \actor => MaybeFiberRelatedBy mapping (leftLookup 1) (rightLookup actor)} image regular)
    Right (Left (omitted, _)) => l3r11CrossedOneNotVestigial sideL omitted
    Right (Right (Left (absent, _))) => noHit
      (trans (sym (cong (map program) absent)) (fst (l3r11CrossedOneTwoPrograms sideL)))
    Right (Right (Right (omitted, _))) => l3r11CrossedOneNotVestigial sideL omitted
  where
    leftLookup : Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
    leftLookup actor = lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach sideL)))

    rightLookup : Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
    rightLookup actor = lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach sideR)))

    program : Fiber Nat Void (const Unit) Unit Void -> (Nat, List (Maybe Nat))
    program fiber = (length (componentProgram (fiberComponent fiber)),
      map registrationYieldTag (componentProgram (fiberComponent fiber)))

    0 noHit : {a : Type} -> {x : a} -> (the (Maybe a) Nothing) = Just x -> Void
    noHit Refl impossible
