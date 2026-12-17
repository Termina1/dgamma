module DGamma.CP5L3R21FirstOpeningPlan

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Restricted plan to the first opening of an exact stamp. Any skipped
||| Begin must identify its actual live foreign stamp, not just another raw
||| actor. A later interpreter consumes this plan on the original checked word.
public export
data L3R21FirstOpeningPlan : (nameEq : DecEq Nat) -> (owner, birth, opening, at : Nat) ->
  GenerationEnvironment Nat -> List (Action Nat Void (const Unit) Unit Void) -> Type where
  L3R21StopAtBegin : {nameEq : DecEq Nat} -> {owner, birth, at : Nat} ->
    {live : GenerationEnvironment Nat} -> {rest : List (Action Nat Void (const Unit) Unit Void)} ->
    (0 stamped : lookupCurrentGeneration @{nameEq} owner live = Just (MkRegistrationGeneration owner birth)) ->
    L3R21FirstOpeningPlan nameEq owner birth at at live (LBegin owner :: rest)
  L3R21PastInsert : {nameEq : DecEq Nat} -> {owner, birth, opening, at, registered : Nat} ->
    {live : GenerationEnvironment Nat} -> {rest : List (Action Nat Void (const Unit) Unit Void)} ->
    {role : Parent Nat} -> {component : Component Void (const Unit) Unit Void} ->
    L3R21FirstOpeningPlan nameEq owner birth opening (S at)
      (advanceGenerationEnvironment @{nameEq} at (OInsert registered role component) live) rest ->
    L3R21FirstOpeningPlan nameEq owner birth opening at live (OInsert registered role component :: rest)
  L3R21PastAdvance : {nameEq : DecEq Nat} -> {owner, birth, opening, at, actor : Nat} ->
    {live : GenerationEnvironment Nat} -> {rest : List (Action Nat Void (const Unit) Unit Void)} ->
    L3R21FirstOpeningPlan nameEq owner birth opening (S at) live rest ->
    L3R21FirstOpeningPlan nameEq owner birth opening at live (LAdvance actor :: rest)
  L3R21PastForeignBegin : {nameEq : DecEq Nat} -> {owner, birth, opening, at, actor : Nat} ->
    {live : GenerationEnvironment Nat} -> {rest : List (Action Nat Void (const Unit) Unit Void)} ->
    (foreign : RegistrationGeneration Nat) ->
    (0 found : lookupCurrentGeneration @{nameEq} actor live = Just foreign) ->
    (0 different : Not (owner = generationName foreign)) ->
    L3R21FirstOpeningPlan nameEq owner birth opening (S at) live rest ->
    L3R21FirstOpeningPlan nameEq owner birth opening at live (LBegin actor :: rest)
