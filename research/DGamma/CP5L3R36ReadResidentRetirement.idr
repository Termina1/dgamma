module DGamma.CP5L3R36ReadResidentRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R36RetiredHasSuffixCause
import DGamma.CP5L3R36RetireOccurrenceForcesTrue
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual final resident cell. True has a physical ORetire
||| after the checked birth; False excludes every such occurrence on the
||| uninterrupted suffix. The rule starts with the actual fresh False bit.
public export
0 l3r36ReadResidentRetirement :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {live : GenerationEnvironment Nat} -> {child, site, parent, parentSite, slot, tag : Nat} ->
  {component : Component Void (const Unit) Unit Void} ->
  (resident : L3R18ResidentBirth protocol origin live child site parent parentSite slot tag component) ->
  (finalCell : Fiber Nat Void (const Unit) Unit Void) ->
  lookupFiber @{nameEq} child (registry end) = Just finalCell ->
  Either
    (LocatedActionOccurrence (ORetire child) (cutTape (l3r15PopCursor (birthCursor (nativeBirth resident)))), retired finalCell = True)
    (Not (ActionOccurs (ORetire child) (cutTape (l3r15PopCursor (birthCursor (nativeBirth resident))))), retired finalCell = False)
l3r36ReadResidentRetirement {nameEq} {keyEq} {end} {child} {parent} {component} resident finalCell atEnd =
  start (birthCursor (nativeBirth resident)) (unbroken resident)
  where
    0 start : {rest : List (Action Nat Void (const Unit) Unit Void)} ->
      (cursor : L3R15Cursor nameEq keyEq (OInsert child (ChildOf parent) component :: rest) end) ->
      L3R17LiveTail nameEq child (cutTape (l3r15PopCursor cursor)) ->
      Either
        (LocatedActionOccurrence (ORetire child) (cutTape (l3r15PopCursor cursor)), retired finalCell = True)
        (Not (ActionOccurs (ORetire child) (cutTape (l3r15PopCursor cursor))), retired finalCell = False)
    start (MkL3R15Cursor before _ (L3R7CheckedNext {middle} _ insertTag checked _ suffix nativeSuffix)) continuous =
      observe suffix (fst (l3r7CheckedWordCapital nativeSuffix)) continuous
        (snd (l3r17FreshAtCheckedInsert nameEq keyEq child (ChildOf parent) component before middle insertTag checked))
        (retired finalCell) Refl
      where
        0 observe : (tape : Transitions middle end) ->
          AlignedTransitions Nat Void Unit Void (const Unit) nameEq keyEq tape -> L3R17LiveTail nameEq child tape ->
          lookupFiber @{nameEq} child (registry middle) = Just (freshFiber component (ChildOf parent)) ->
          (observed : Bool) -> retired finalCell = observed ->
          Either (LocatedActionOccurrence (ORetire child) tape, retired finalCell = True)
            (Not (ActionOccurs (ORetire child) tape), retired finalCell = False)
        observe tape aligned _ freshFound True applied = Left
          (l3r36RetiredHasSuffixCause nameEq keyEq tape aligned child
            (freshFiber component (ChildOf parent)) finalCell freshFound Refl atEnd applied, applied)
        observe _ aligned uninterrupted _ False clean = Right
          (\occurs => case trans (sym clean) (l3r36RetireOccurrenceForcesTrue child aligned uninterrupted occurs finalCell atEnd) of
            Refl impossible, clean)
