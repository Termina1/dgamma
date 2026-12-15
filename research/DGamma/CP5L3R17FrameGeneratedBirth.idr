module DGamma.CP5L3R17FrameGeneratedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17LiveTailFrame
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the birth packet's own checked Insert and its uninterrupted
||| suffix all the way to the original endpoint lookup.
public export
0 l3r17FrameGeneratedBirth :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {child, site, parent, parentSite, slot, tag : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (born : L3R17GeneratedBirth protocol origin child site parent parentSite slot tag component) ->
  L3R17LiveTail nameEq child (cutTape (l3r15PopCursor (birthCursor born))) ->
  (finalCell : Fiber Nat Void (const Unit) Unit Void **
    ( lookupFiber @{nameEq} child (registry end) = Just finalCell,
      fiberComponent finalCell = component, fiberParent finalCell = ChildOf parent ))
l3r17FrameGeneratedBirth {nameEq} {keyEq} {end} {child} {parent} {component} born residence =
  start (birthCursor born) residence
  where
    0 start : {rest : List (Action Nat Void (const Unit) Unit Void)} ->
      (cursor : L3R15Cursor nameEq keyEq (OInsert child (ChildOf parent) component :: rest) end) ->
      L3R17LiveTail nameEq child (cutTape (l3r15PopCursor cursor)) ->
      (finalCell : Fiber Nat Void (const Unit) Unit Void **
        ( lookupFiber @{nameEq} child (registry end) = Just finalCell,
          fiberComponent finalCell = component, fiberParent finalCell = ChildOf parent ))
    start (MkL3R15Cursor before _ (L3R7CheckedNext {middle} _ rule checked _ _ tail)) uninterrupted =
      l3r17LiveTailFrame child tail uninterrupted (freshFiber component (ChildOf parent))
        (snd (l3r17FreshAtCheckedInsert nameEq keyEq child (ChildOf parent) component before middle rule checked))
