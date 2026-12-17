module DGamma.CP5L3R28LeftOmission

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedInertVestigial
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28CrossedRosters
import DGamma.CP5L3R28RightReach
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only left 2 and 3 need omission. Their actual inert controls are reused
||| on the unchanged False tape, with stamps from the new bilateral tree.
public export
0 l3r28LeftOmission : (third : Bool) ->
  VestigialEndpointGeneration Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (leftFinalGenerations l3r28CrossedRegistration) (leftDeletedGenerations l3r28CrossedRegistration)
    (if third then 3 else 2) (DPair.fst (l3r7FixtureReach False))
l3r28LeftOmission False = case l3r28CrossedRosters of
  (live, _, dropped, _) => l3r11CrossedInertVestigial False False (MkRegistrationGeneration 2 4)
    (trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) live) Refl)
    (replace {p = Elem (MkRegistrationGeneration 2 4)} (sym dropped) (There Here))
l3r28LeftOmission True = case l3r28CrossedRosters of
  (live, _, dropped, _) => l3r11CrossedInertVestigial False True (MkRegistrationGeneration 3 8)
    (trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 3) live) Refl)
    (replace {p = Elem (MkRegistrationGeneration 3 8)} (sym dropped) Here)
