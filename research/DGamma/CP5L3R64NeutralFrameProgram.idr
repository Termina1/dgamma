module DGamma.CP5L3R64NeutralFrameProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64AlignedEdge
import DGamma.CP5L3R64NeutralOwnerProgram
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any original neutral frame for the one queried actor. No
||| partition or word is changed even when the owner completes a program.
public export
0 l3r64NeutralFrameProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> (edge : Transition before afterState) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions edge remaining) = whole) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (0 neutral : l3r60NeutralCheck edge = True) -> {selected : List (L3R61Forward whole)} ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry before)) ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry afterState))
l3r64NeutralFrameProgram nameEq keyEq actor {before} {afterState} physical edge remaining split aligned neutral {selected} prior =
  case l3r64AlignedEdge nameEq keyEq physical edge remaining split aligned of
    (action ** tag ** checked ** exact) => case decEq @{nameEq} actor (actionOwner action) of
      No foreignName => replace {p = l3r64ProgramRow nameEq keyEq actor selected}
        (sym (l3r48CheckedForeignLookup nameEq keyEq actor before afterState action tag checked foreignName)) prior
      Yes same => replace
        {p = \nameAt => l3r64ProgramRow nameEq keyEq nameAt selected (lookupFiber @{nameEq} nameAt (registry afterState))}
        (sym same) (l3r64NeutralOwnerProgram nameEq keyEq before afterState action tag checked
          (replace {p = \e => l3r60NeutralCheck e = True} exact neutral)
          (replace {p = \nameAt => l3r64ProgramRow nameEq keyEq nameAt selected (lookupFiber @{nameEq} nameAt (registry before))}
            same prior))
