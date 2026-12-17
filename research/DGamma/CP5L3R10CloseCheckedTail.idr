module DGamma.CP5L3R10CloseCheckedTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10InstalledWord
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Close the actual opening with the actual Unload at the requested relative
||| offset. The stored interior includes all foreign edges and is installed
||| throughout. The returned suffix still refers to the source trace.
public export
0 l3r10CloseCheckedTail :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (actor, insideLength : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  Maybe (lastInstalled : SystemState Nat Void (const Unit) Unit Void **
    afterClose : SystemState Nat Void (const Unit) Unit Void **
    interior : Transitions first lastInstalled **
    closing : UnloadStep nameEq keyEq actor lastInstalled afterClose **
    later : Transitions afterClose end **
    (InstalledTrace Nat Void Unit Void (const Unit) nameEq keyEq actor interior,
      transitionCount interior = insideLength,
      appendTransitions interior (MoreTransitions (unloadTransition closing) later) = tape))
l3r10CloseCheckedTail {nameEq} {keyEq} {first} {end} {tape} actor insideLength checked =
  case l3r10CutCheckedWord insideLength checked of
    Nothing => Nothing
    Just (cut ** (interior ** (remainder ** (interiorWord, remainderWord, insideExact, split)))) =>
      inspect interior interiorWord remainderWord insideExact split
  where
    0 inspect : {cut : SystemState Nat Void (const Unit) Unit Void} ->
      {earlierOps, laterOps : List (Action Nat Void (const Unit) Unit Void)} ->
      {remainder : Transitions cut end} -> (interior : Transitions first cut) ->
      L3R7CheckedWord nameEq keyEq earlierOps interior ->
      L3R7CheckedWord nameEq keyEq laterOps remainder ->
      (0 count : transitionCount interior = insideLength) ->
      (0 split : appendTransitions interior remainder = tape) ->
      Maybe (lastInstalled : SystemState Nat Void (const Unit) Unit Void **
        afterClose : SystemState Nat Void (const Unit) Unit Void **
        exactInterior : Transitions first lastInstalled **
        closing : UnloadStep nameEq keyEq actor lastInstalled afterClose **
        later : Transitions afterClose end **
        (InstalledTrace Nat Void Unit Void (const Unit) nameEq keyEq actor exactInterior,
          transitionCount exactInterior = insideLength,
          appendTransitions exactInterior (MoreTransitions (unloadTransition closing) later) = tape))
    inspect {cut} interior interiorWord
      (L3R7CheckedNext {middle = afterClose} (LUnload owner) LUnloadTag equation tailWord tail checkedTail)
      count split = case decEq @{nameEq} owner actor of
        No _ => Nothing
        Yes Refl => case l3r10InstalledWord actor interiorWord of
          Nothing => Nothing
          Just installed => Just (cut ** afterClose ** interior ** MkUnloadStep equation ** tail **
            (installed, count, split))
    inspect interior interiorWord remainderWord count split = Nothing
