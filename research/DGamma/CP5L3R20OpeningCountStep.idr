module DGamma.CP5L3R20OpeningCountStep

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20PriorOpenings
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Other checked edges never undo a counted opening of this stamp.
public export
0 l3r20OpeningCountStep :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {action : Action Nat Void (const Unit) Unit Void} ->
  (stamp : RegistrationGeneration Nat) ->
  (cursor : L3R15Cursor nameEq keyEq (action :: rest) end) ->
  (earlier : L3R17CursorPrefix origin site live cursor) ->
  LTE (l3r20PriorOpenings stamp earlier) (l3r20PriorOpenings stamp (L3R17PrefixNext cursor earlier))
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (OInsert _ _ _) _ _ _ _ _)) _ = reflexive
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (ORetire _) _ _ _ _ _)) _ = reflexive
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (ORemove _) _ _ _ _ _)) _ = reflexive
l3r20OpeningCountStep {nameEq} {live} stamp
  cursor@(MkL3R15Cursor _ _ (L3R7CheckedNext (LBegin owner) _ _ _ _ _)) earlier =
  readStamp (lookupCurrentGeneration @{nameEq} owner live) Refl
  where
    0 wanted : Type
    wanted = LTE (l3r20PriorOpenings stamp earlier) (l3r20PriorOpenings stamp (L3R17PrefixNext cursor earlier))

    0 readStamp : (seen : Maybe (RegistrationGeneration Nat)) ->
      lookupCurrentGeneration @{nameEq} owner live = seen -> wanted
    readStamp Nothing found = rewrite found in reflexive
    readStamp (Just seen) found = readOwner
      (decEq @{nameEq} (generationName stamp) (generationName seen)) Refl
      where
        0 readOwner : (answer : Dec (generationName stamp = generationName seen)) ->
          decEq @{nameEq} (generationName stamp) (generationName seen) = answer -> wanted
        readOwner (No _) same = rewrite found in rewrite same in reflexive
        readOwner (Yes _) same = readBirth
          (decEq @{nameEq} (generationBirthOrdinal stamp) (generationBirthOrdinal seen)) Refl
          where
            0 readBirth : (answer : Dec (generationBirthOrdinal stamp = generationBirthOrdinal seen)) ->
              decEq @{nameEq} (generationBirthOrdinal stamp) (generationBirthOrdinal seen) = answer -> wanted
            readBirth (No _) atBirth = rewrite found in rewrite same in rewrite atBirth in reflexive
            readBirth (Yes _) atBirth =
              rewrite found in rewrite same in rewrite atBirth in lteSuccRight reflexive
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LAdvance _) _ _ _ _ _)) _ = reflexive
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LDivert _) _ _ _ _ _)) _ = reflexive
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LLeave _) _ _ _ _ _)) _ = reflexive
l3r20OpeningCountStep _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LUnload _) _ _ _ _ _)) _ = reflexive
