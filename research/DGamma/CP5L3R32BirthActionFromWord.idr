module DGamma.CP5L3R32BirthActionFromWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R16WordSiteUnique
import DGamma.CP5L3R32LocatedGeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the supplied birth against the checked word of that same tape.
||| The located occurrence and stamp, not the current cell, identify the action.
public export
0 l3r32BirthActionFromWord :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first finalState} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {selected : Nat} -> {stamp : RegistrationGeneration Nat} ->
  L3R7CheckedWord nameEq keyEq word tape ->
  (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tape selected stamp) ->
  (expected : Action Nat Void (const Unit) Unit Void) ->
  L3R10WordSite (generationBirthOrdinal stamp) word expected ->
  OInsert selected (ChildOf (birthParent birth)) (birthComponent birth) = expected
l3r32BirthActionFromWord {tape} {selected} {stamp} checked
    (MkL3R32LocatedGeneratedBirth parent component located stampExact) expected site =
  l3r16WordSiteUnique
    (l3r10CheckedWordSite checked (generationBirthOrdinal stamp)
      (OInsert selected (ChildOf parent) component)
      (trans (cong (\n => rawClosingActionAt Nat Void Unit Void (const Unit) n tape)
        (cong generationBirthOrdinal stampExact))
        (rawClosingActionAtLocated Nat Void Unit Void (const Unit) tape
          (OInsert selected (ChildOf parent) component) located))) site
