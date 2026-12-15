module DGamma.CP5L3R11CrossedMappedLookups

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R11CrossedRosterCoupling
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The proposed maps satisfy both complete current-lookup equations on the
||| supplied registration tree, independently of the program mismatch.
public export
0 l3r11CrossedMappedLookups : (sideL, sideR : Bool) ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (snd l3r7SiblingRenamings)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (actor : Nat) ->
  ( lookupCurrentGeneration @{the (DecEq Nat) %search} (renameForward (fst l3r7SiblingRenamings) actor)
      (rightFinalGenerations registered) =
      map (generationForward (snd l3r7SiblingRenamings))
        (lookupCurrentGeneration @{the (DecEq Nat) %search} actor (leftFinalGenerations registered)),
    lookupCurrentGeneration @{the (DecEq Nat) %search} (renameBackward (fst l3r7SiblingRenamings) actor)
      (leftFinalGenerations registered) =
      map (generationBackward (snd l3r7SiblingRenamings))
        (lookupCurrentGeneration @{the (DecEq Nat) %search} actor (rightFinalGenerations registered)))
l3r11CrossedMappedLookups sideL sideR registered actor =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) =>
      ( trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} (renameForward (fst l3r7SiblingRenamings) actor)) liveR)
          (trans (l3r11CrossedRosterCoupling actor) (cong (mapped (generationForward (snd l3r7SiblingRenamings))) (sym liveL))),
        trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} (renameBackward (fst l3r7SiblingRenamings) actor)) liveL)
          (trans (l3r11CrossedRosterCoupling actor) (cong (mapped (generationBackward (snd l3r7SiblingRenamings))) (sym liveR))))
  where
    mapped : (RegistrationGeneration Nat -> RegistrationGeneration Nat) -> GenerationEnvironment Nat -> Maybe (RegistrationGeneration Nat)
    mapped direction environment = map direction (lookupCurrentGeneration @{the (DecEq Nat) %search} actor environment)
