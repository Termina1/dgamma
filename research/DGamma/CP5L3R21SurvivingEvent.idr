module DGamma.CP5L3R21SurvivingEvent

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R21NoUnloadWord
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Quantifiers
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Authentic CP3 survival at the history scanner's own event, on its
||| checked tail. It does not import the endpoint or the birth matcher.
public export
0 l3r21SurvivingEvent : (side : Bool) ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (drop (if side then 6 else 4) (l3r21RetainedWord side)) tape ->
  SurvivingRegistration
    (registrationEventAt @{the (DecEq Nat) %search} (if side then 5 else 3)
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) (if side then 5 else 3) 0 emptyRegistrationIndex
        (l3r21RetainedWord side)) (if side then 2 else 1) 0 (l3r7FixtureComponent 3)) tape
l3r21SurvivingEvent False tail = MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 0 0) 2)
  Refl (l3r21NoUnloadWord 0 tail [advance, advance, begin, advance, begin, advance])
  where
    0 advance : {owner : Nat} -> Not (the (Action Nat Void (const Unit) Unit Void) (LAdvance owner) = LUnload 0)
    advance Refl impossible

    0 begin : {owner : Nat} -> Not (the (Action Nat Void (const Unit) Unit Void) (LBegin owner) = LUnload 0)
    begin Refl impossible
l3r21SurvivingEvent True tail = MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4)
  Refl (l3r21NoUnloadWord 0 tail [advance, advance, begin, advance])
  where
    0 advance : {owner : Nat} -> Not (the (Action Nat Void (const Unit) Unit Void) (LAdvance owner) = LUnload 0)
    advance Refl impossible

    0 begin : {owner : Nat} -> Not (the (Action Nat Void (const Unit) Unit Void) (LBegin owner) = LUnload 0)
    begin Refl impossible
