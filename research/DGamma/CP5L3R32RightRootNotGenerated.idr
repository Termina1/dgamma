module DGamma.CP5L3R32RightRootNotGenerated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R32BirthActionFromWord
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| At the actual right stamp 0@0 the original action is an external birth.
||| No endpoint registry observation is needed to rule out a generated birth.
public export
0 l3r32RightRootNotGenerated :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first finalState} ->
  {later : List (Action Nat Void (const Unit) Unit Void)} -> {selected : Nat} ->
  L3R7CheckedWord nameEq keyEq (l3r7FixtureWord True ++ later) tape ->
  Not (L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tape selected
    (MkRegistrationGeneration 0 0))
l3r32RightRootNotGenerated checked birth =
  case cong parentAt (l3r32BirthActionFromWord checked birth
      (OInsert 0 Root (l3r7FixtureComponent 0)) L3R10WordHead) of
    Refl impossible
  where
    parentAt : Action Nat Void (const Unit) Unit Void -> Parent Nat
    parentAt (OInsert _ parent _) = parent
    parentAt _ = Root
