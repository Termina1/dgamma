module DGamma.CP5L3R32BirthWidthFromWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R32BirthActionFromWord
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read only the width from the actual original action at that stamp.
public export
0 l3r32BirthWidthFromWord :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first finalState} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {selected : Nat} -> {stamp : RegistrationGeneration Nat} ->
  L3R7CheckedWord nameEq keyEq word tape ->
  (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tape selected stamp) ->
  (actor : Nat) -> (parent : Parent Nat) ->
  (component : Component Void (const Unit) Unit Void) ->
  L3R10WordSite (generationBirthOrdinal stamp) word (OInsert actor parent component) ->
  length (componentProgram (birthComponent birth)) = length (componentProgram component)
l3r32BirthWidthFromWord checked birth actor parent component site =
  cong width (l3r32BirthActionFromWord checked birth (OInsert actor parent component) site)
  where
    width : Action Nat Void (const Unit) Unit Void -> Nat
    width (OInsert _ _ payload) = length (componentProgram payload)
    width _ = 0
