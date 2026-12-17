module DGamma.CP5L3R21OpeningFromCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20NativeOpening
import DGamma.CP5L3R20PriorOpenings
import Decidable.Equality

%default total
%unbound_implicits off

||| An observed cut is an opening only if the owner really has the
||| requested live stamp there. Derive the episode rank from that prefix.
public export
0 l3r21OpeningFromCut :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  (owner, birth, site : Nat) ->
  Maybe (live : GenerationEnvironment Nat ** cut : L3R15Cursor nameEq keyEq (LBegin owner :: rest) end **
    L3R17CursorPrefix origin site live cut) ->
  Maybe (episode : Nat ** L3R20NativeOpening origin owner birth site episode)
l3r21OpeningFromCut _ _ _ Nothing = Nothing
l3r21OpeningFromCut {nameEq} {origin} owner birth site (Just (live ** cut ** scanned)) =
  observe (lookupCurrentGeneration @{nameEq} owner live) Refl
  where
    0 observe : (seen : Maybe (RegistrationGeneration Nat)) ->
      (0 found : lookupCurrentGeneration @{nameEq} owner live = seen) ->
      Maybe (episode : Nat ** L3R20NativeOpening origin owner birth site episode)
    observe Nothing _ = Nothing
    observe (Just (MkRegistrationGeneration seenOwner seenBirth)) found =
      case decEq @{nameEq} owner seenOwner of
        No _ => Nothing
        Yes sameOwner => case decEq @{nameEq} birth seenBirth of
          No _ => Nothing
          Yes sameBirth => (Just (l3r20PriorOpenings (MkRegistrationGeneration owner birth) scanned **
            MkL3R20NativeOpening _ cut live scanned
              (trans found (cong Just (trans
                (cong (\n => MkRegistrationGeneration n seenBirth) (sym sameOwner))
                (cong (MkRegistrationGeneration owner) (sym sameBirth))))) Refl))
