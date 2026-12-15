module DGamma.CP5L3R20OpeningAdvances

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20NativeOpening
import DGamma.CP5L3R20PriorOpenings
import Decidable.Equality

%default total
%unbound_implicits off

||| Consuming this actual stamped Begin advances the count for the same
||| birth. Thus a repeated opening cannot be treated as a reset.
public export
0 l3r20OpeningAdvances :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {owner, birth, opening, episode : Nat} ->
  (observed : L3R20NativeOpening origin owner birth opening episode) ->
  l3r20PriorOpenings (MkRegistrationGeneration owner birth)
    (L3R17PrefixNext (beforeCut observed) (openingPrefix observed)) = S episode
l3r20OpeningAdvances {nameEq} {origin} {owner} {birth} {opening} {episode}
  (MkL3R20NativeOpening _ native@(MkL3R15Cursor _ _ (L3R7CheckedNext (LBegin _) _ _ _ _ _))
    live scanned found exact) =
  proveOwner (decEq @{nameEq} owner owner) Refl
  where
    0 goal : Type
    goal = l3r20PriorOpenings (MkRegistrationGeneration owner birth)
      (L3R17PrefixNext native scanned) = S episode

    0 proveOwner : (answer : Dec (owner = owner)) -> decEq @{nameEq} owner owner = answer -> goal
    proveOwner (No no) _ = void (no Refl)
    proveOwner (Yes _) sameOwner = proveBirth (decEq @{nameEq} birth birth) Refl
      where
        0 proveBirth : (answer : Dec (birth = birth)) -> decEq @{nameEq} birth birth = answer -> goal
        proveBirth (No no) _ = void (no Refl)
        proveBirth (Yes _) sameBirth =
          rewrite found in rewrite sameOwner in rewrite sameBirth in cong S exact
