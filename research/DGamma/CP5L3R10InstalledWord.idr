module DGamma.CP5L3R10InstalledWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5L3R7CheckedWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate installedness on the actual interior of one checked cut, with
||| the same native dictionaries and endpoints used by its rule equations.
public export
0 l3r10InstalledWord :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (actor : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  Maybe (InstalledTrace Nat Void Unit Void (const Unit) nameEq keyEq actor tape)
l3r10InstalledWord {nameEq} {first} actor L3R7CheckedEnd =
  case decEq (installedAt @{nameEq} actor first) True of
    Yes installed => Just (InstalledEnd installed)
    No _ => Nothing
l3r10InstalledWord {nameEq} {first} actor (L3R7CheckedNext action tag checked actions tail checkedTail) =
  case decEq (installedAt @{nameEq} actor first) True of
    No _ => Nothing
    Yes installed => case l3r10InstalledWord actor checkedTail of
      Nothing => Nothing
      Just later => Just (InstalledStep action tag checked tail installed later)
