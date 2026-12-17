module DGamma.CP5L3R17CursorPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the original checked cursor, consuming exactly one native edge
||| per constructor. Only insert/remove affect the live-generation index.
||| The start coordinate is zero; no registration matching is involved.
public export
data L3R17CursorPrefix :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  L3R15Cursor nameEq keyEq ops end -> Nat -> GenerationEnvironment Nat ->
  L3R15Cursor nameEq keyEq rest end -> Type where
  L3R17PrefixStart :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    (origin : L3R15Cursor nameEq keyEq ops end) ->
    L3R17CursorPrefix origin 0 [] origin
  L3R17PrefixNext :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} ->
    {site : Nat} -> {live : GenerationEnvironment Nat} ->
    {action : Action Nat Void (const Unit) Unit Void} ->
    (current : L3R15Cursor nameEq keyEq (action :: rest) end) ->
    L3R17CursorPrefix origin site live current ->
    L3R17CursorPrefix origin (S site) (advanceGenerationEnvironment @{nameEq} site action live)
      (l3r15PopCursor current)
