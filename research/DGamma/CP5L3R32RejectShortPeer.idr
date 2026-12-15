module DGamma.CP5L3R32RejectShortPeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32LeftOneBirthWidth
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R32RightTwoBirthWidth
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Refute any length packet whose actual peer lookup is 2@4, on either
||| eligible right tape. The contradiction compares the two ORIGINAL births.
public export
0 l3r32RejectShortPeer :
  {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {right : Transitions first finalState} ->
  {later : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (l3r7FixtureWord True ++ later) right ->
  {current : GenerationEnvironment Nat} -> {image : Nat} ->
  (pair : L3R32BirthLengthAt Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) right current 1 image (MkRegistrationGeneration 1 2)) ->
  lookupCurrentGeneration @{the (DecEq Nat) %search} image current = Just (MkRegistrationGeneration 2 4) -> Void
l3r32RejectShortPeer {later} checked
    (MkL3R32BirthLengthAt born stamp current located sameLength) found =
  case justInjective (trans (sym current) found) of
    Refl => case trans (sym (l3r32LeftOneBirthWidth born))
      (trans sameLength (l3r32RightTwoBirthWidth {later} checked located)) of
        Refl impossible
