module DGamma.CP5L3R17Birth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinguish an authentic external root from an authentic native yield.
||| No arbitrary current-generation map can populate either arm.
public export
data L3R17Birth :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  RegistrationProtocol Void (const Unit) Unit Void -> L3R15Cursor nameEq keyEq ops end ->
  Nat -> Nat -> Component Void (const Unit) Unit Void -> Type where
  L3R17BornExternal :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} ->
    {root, site, externalSlot : Nat} -> {component : Component Void (const Unit) Unit Void} ->
    L3R17ExternalBirth origin root site externalSlot component ->
    L3R17Birth protocol origin root site component
  L3R17BornGenerated :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {ops : List (Action Nat Void (const Unit) Unit Void)} ->
    {end : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {origin : L3R15Cursor nameEq keyEq ops end} ->
    {child, site, parent, parentSite, slot, tag : Nat} ->
    {component : Component Void (const Unit) Unit Void} ->
    L3R17GeneratedBirth protocol origin child site parent parentSite slot tag component ->
    L3R17Birth protocol origin child site component
