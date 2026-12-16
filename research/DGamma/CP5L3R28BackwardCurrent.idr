module DGamma.CP5L3R28BackwardCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R28RosterLookups
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Every right current stamp is mapped: 0 back to 0 and 2 back to 1.
public export
0 l3r28BackwardCurrent : (actor : Nat) -> (stamp : RegistrationGeneration Nat) ->
  lookupCurrentGeneration @{the (DecEq Nat) %search} actor (rightFinalGenerations l3r28CrossedRegistration) = Just stamp ->
  (peer : RegistrationGeneration Nat **
    (generationBackward (snd l3r7SiblingRenamings) stamp = peer,
     lookupCurrentGeneration @{the (DecEq Nat) %search} (renameBackward (fst l3r7SiblingRenamings) actor)
       (leftFinalGenerations l3r28CrossedRegistration) = Just peer))
l3r28BackwardCurrent Z stamp found = (generationBackward (snd l3r7SiblingRenamings) stamp **
  (Refl, trans (fst (l3r28RosterLookups 0))
    (cong (map (generationBackward (snd l3r7SiblingRenamings))) (trans (sym (snd (l3r28RosterLookups 0))) found))))
l3r28BackwardCurrent (S Z) _ found = void (nothingIsNotJust (trans (sym (snd (l3r28RosterLookups 1))) found))
l3r28BackwardCurrent (S (S Z)) stamp found = (generationBackward (snd l3r7SiblingRenamings) stamp **
  (Refl, trans (fst (l3r28RosterLookups 1))
    (cong (map (generationBackward (snd l3r7SiblingRenamings))) (trans (sym (snd (l3r28RosterLookups 2))) found))))
l3r28BackwardCurrent (S (S (S rest))) _ found =
  void (nothingIsNotJust (trans (sym (snd (l3r28RosterLookups (S (S (S rest)))))) found))
