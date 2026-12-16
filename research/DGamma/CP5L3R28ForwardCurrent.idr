module DGamma.CP5L3R28ForwardCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28LeftOmission
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R28RosterLookups
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Current 0 and 1 map to the real right 0 and 2. Current left 2 and 3
||| use their own checked vestigial omissions, never absence as a premise.
public export
0 l3r28ForwardCurrent : (actor : Nat) -> (stamp : RegistrationGeneration Nat) ->
  lookupCurrentGeneration @{the (DecEq Nat) %search} actor (leftFinalGenerations l3r28CrossedRegistration) = Just stamp ->
  Either
    (VestigialEndpointGeneration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (leftFinalGenerations l3r28CrossedRegistration) (leftDeletedGenerations l3r28CrossedRegistration)
      actor (DPair.fst (l3r7FixtureReach False)))
    (peer : RegistrationGeneration Nat **
      (generationForward (snd l3r7SiblingRenamings) stamp = peer,
       lookupCurrentGeneration @{the (DecEq Nat) %search} (renameForward (fst l3r7SiblingRenamings) actor)
         (rightFinalGenerations l3r28CrossedRegistration) = Just peer))
l3r28ForwardCurrent Z stamp found = Right (generationForward (snd l3r7SiblingRenamings) stamp **
  (Refl, trans (snd (l3r28RosterLookups 0))
    (cong (map (generationForward (snd l3r7SiblingRenamings))) (trans (sym (fst (l3r28RosterLookups 0))) found))))
l3r28ForwardCurrent (S Z) stamp found = Right (generationForward (snd l3r7SiblingRenamings) stamp **
  (Refl, trans (snd (l3r28RosterLookups 2))
    (cong (map (generationForward (snd l3r7SiblingRenamings))) (trans (sym (fst (l3r28RosterLookups 1))) found))))
l3r28ForwardCurrent (S (S Z)) _ _ = Left (l3r28LeftOmission False)
l3r28ForwardCurrent (S (S (S Z))) _ _ = Left (l3r28LeftOmission True)
l3r28ForwardCurrent (S (S (S (S rest)))) _ found =
  void (nothingIsNotJust (trans (sym (fst (l3r28RosterLookups (S (S (S (S rest))))))) found))
