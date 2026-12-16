module DGamma.CP5L3R32RightTwoBirthWidth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R32BirthWidthFromWord
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a given native checked right tape, with either suffix in the two
||| tests. No equality of the independently reached prefixes is assumed.
public export
0 l3r32RightTwoBirthWidth :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first finalState} ->
  {later : List (Action Nat Void (const Unit) Unit Void)} -> {selected : Nat} ->
  L3R7CheckedWord nameEq keyEq (l3r7FixtureWord True ++ later) tape ->
  (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tape selected
    (MkRegistrationGeneration 2 4)) ->
  length (componentProgram (birthComponent birth)) = 1
l3r32RightTwoBirthWidth checked birth = l3r32BirthWidthFromWord checked birth 2 (ChildOf 0)
  (l3r7FixtureComponent 2) (L3R10WordTail (L3R10WordTail (L3R10WordTail (L3R10WordTail L3R10WordHead))))
