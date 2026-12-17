module DGamma.CP5L3R20PrefixExtension

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Later prefix built by appending checked edges to this very prefix.
||| No ordinal inequality by itself identifies the prefix witnesses.
public export
data L3R20PrefixExtension :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, headOps, tailOps : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {siteA, siteB : Nat} -> {liveA, liveB : GenerationEnvironment Nat} ->
  {cutA : L3R15Cursor nameEq keyEq headOps end} -> {cutB : L3R15Cursor nameEq keyEq tailOps end} ->
  L3R17CursorPrefix origin siteA liveA cutA -> L3R17CursorPrefix origin siteB liveB cutB -> Type where
  L3R20SamePrefix :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
    {live : GenerationEnvironment Nat} -> {cut : L3R15Cursor nameEq keyEq rest end} ->
    (seen : L3R17CursorPrefix origin site live cut) -> L3R20PrefixExtension seen seen
  L3R20LaterPrefix :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops, headOps, rest : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} ->
    {siteA, siteB : Nat} -> {liveA, liveB : GenerationEnvironment Nat} ->
    {cutA : L3R15Cursor nameEq keyEq headOps end} ->
    {action : Action Nat Void (const Unit) Unit Void} ->
    (cursor : L3R15Cursor nameEq keyEq (action :: rest) end) ->
    (last : L3R17CursorPrefix origin siteB liveB cursor) ->
    {first : L3R17CursorPrefix origin siteA liveA cutA} ->
    L3R20PrefixExtension first last -> L3R20PrefixExtension first (L3R17PrefixNext cursor last)
