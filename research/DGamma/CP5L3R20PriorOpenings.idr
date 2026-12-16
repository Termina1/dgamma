module DGamma.CP5L3R20PriorOpenings

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Count prior checked Begin edges of one exact live generation. Counts
||| do not reset on another Begin, and a reused raw name does not continue
||| the retired generation's count. The count is local to this tape.
public export
0 l3r20PriorOpenings :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {current : L3R15Cursor nameEq keyEq rest end} ->
  RegistrationGeneration Nat -> L3R17CursorPrefix origin site live current -> Nat
l3r20PriorOpenings _ (L3R17PrefixStart _) = Z
l3r20PriorOpenings {nameEq} selected (L3R17PrefixNext {live = before}
  (MkL3R15Cursor _ _ (L3R7CheckedNext action _ _ _ _ _)) earlier) = case action of
    LBegin owner => case lookupCurrentGeneration @{nameEq} owner before of
      Nothing => l3r20PriorOpenings selected earlier
      Just seen => case decEq @{nameEq} (generationName selected) (generationName seen) of
        No _ => l3r20PriorOpenings selected earlier
        Yes _ => case decEq @{nameEq} (generationBirthOrdinal selected) (generationBirthOrdinal seen) of
          No _ => l3r20PriorOpenings selected earlier
          Yes _ => S (l3r20PriorOpenings selected earlier)
    _ => l3r20PriorOpenings selected earlier
