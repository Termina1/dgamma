module DGamma.CP5L3R21RealizeFirstOpening

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20NativeOpening
import DGamma.CP5L3R20PriorOpenings
import DGamma.CP5L3R21FirstOpeningPlan
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the native marker in lockstep with the concrete checked word.
||| The foreign-Begin case consumes a live-generation observation and a
||| negative name comparison. The proof never compares proof-object cursors.
public export
0 l3r21RealizeFirstOpening :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} -> {owner, birth, opening : Nat} ->
  (origin : L3R15Cursor nameEq keyEq ops end) ->
  L3R21FirstOpeningPlan nameEq owner birth opening 0 [] ops ->
  L3R20NativeOpening origin owner birth opening 0
l3r21RealizeFirstOpening {nameEq} {keyEq} {end} {owner} {birth} {opening} origin plan =
  go origin plan (L3R17PrefixStart origin) Refl
  where
    0 go : {word : List (Action Nat Void (const Unit) Unit Void)} ->
      {at : Nat} -> {live : GenerationEnvironment Nat} ->
      (cursor : L3R15Cursor nameEq keyEq word end) ->
      L3R21FirstOpeningPlan nameEq owner birth opening at live word ->
      (scanned : L3R17CursorPrefix origin at live cursor) ->
      (0 rankZero : l3r20PriorOpenings (MkRegistrationGeneration owner birth) scanned = 0) ->
      L3R20NativeOpening origin owner birth opening 0
    go {live} cursor (L3R21StopAtBegin stamped) scanned rankZero =
      MkL3R20NativeOpening _ cursor live scanned stamped rankZero
    go cursor@(MkL3R15Cursor _ _ (L3R7CheckedNext (OInsert _ _ _) _ _ _ _ _))
      (L3R21PastInsert later) scanned rankZero =
        go (l3r15PopCursor cursor) later (L3R17PrefixNext cursor scanned) rankZero
    go cursor@(MkL3R15Cursor _ _ (L3R7CheckedNext (LAdvance _) _ _ _ _ _))
      (L3R21PastAdvance later) scanned rankZero =
        go (l3r15PopCursor cursor) later (L3R17PrefixNext cursor scanned) rankZero
    go cursor@(MkL3R15Cursor _ _ (L3R7CheckedNext (LBegin _) _ _ _ _ _))
      (L3R21PastForeignBegin foreign found different later) scanned rankZero =
        go (l3r15PopCursor cursor) later (L3R17PrefixNext cursor scanned)
          (observe (decEq @{nameEq} owner (generationName foreign)) Refl)
      where
        0 observe : (answer : Dec (owner = generationName foreign)) ->
          decEq @{nameEq} owner (generationName foreign) = answer ->
          l3r20PriorOpenings (MkRegistrationGeneration owner birth) (L3R17PrefixNext cursor scanned) = 0
        observe (Yes equal) _ = void (different equal)
        observe (No _) readback = rewrite found in rewrite readback in rankZero
