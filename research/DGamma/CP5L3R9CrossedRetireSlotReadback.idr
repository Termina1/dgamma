module DGamma.CP5L3R9CrossedRetireSlotReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R9CrossedControlWord
import DGamma.CP5L3R9CrossedRootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Diagnostic at one generated retirement of the archived crossed tapes.
||| Read the birth stamp from the control word, then inspect the *actual*
||| next edge after that birth. Return a slot only if that edge is a native
||| root L-Iter with a nonempty source cursor. No generic next-edge law.
public export
0 l3r9CrossedRetireSlotReadback : (order : Bool) -> (retirement : Nat) ->
  Maybe (RegistrationGeneration Nat, Nat, Maybe Nat)
l3r9CrossedRetireSlotReadback order retirement = visit (l3r9CrossedControlWord order)
  where
    0 visit : List (Nat, Bool, RegistrationGeneration Nat) -> Maybe (RegistrationGeneration Nat, Nat, Maybe Nat)
    visit [] = Nothing
    visit ((site, True, stamp) :: rest) = visit rest
    visit ((site, False, stamp) :: rest) = case decEq @{the (DecEq Nat) %search} retirement site of
      No _ => visit rest
      Yes _ => case l3r9CrossedRootCursor order (S (generationBirthOrdinal stamp)) of
        Just (True, LIterTag, Just (_, pending :: _), _) => Just (stamp, S (generationBirthOrdinal stamp), pending)
        _ => Nothing
