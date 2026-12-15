module DGamma.CP5L3R20AlignedActivationPath

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R20ActivationPair
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence that the actual coordinates of each edge use the same
||| certified pair. Equal raw slot/tag integers alone cannot construct an
||| edge: its two parent stamps and Begin sites must inhabit that pair.
public export
data L3R20AlignedActivationPath :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} ->
  {right : L3R15Cursor nameEq keyEq opsR endR} ->
  List (L3R20ActivationPair protocol left right) ->
  List (Nat, Nat, Nat, Nat, Nat) -> List (Nat, Nat, Nat, Nat, Nat) -> Type where
  L3R20AtRoots :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
    {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {left : L3R15Cursor nameEq keyEq opsL endL} ->
    {right : L3R15Cursor nameEq keyEq opsR endR} ->
    {pairs : List (L3R20ActivationPair protocol left right)} ->
    L3R20AlignedActivationPath pairs [] []
  L3R20AtActivation :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
    {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {left : L3R15Cursor nameEq keyEq opsL endL} ->
    {right : L3R15Cursor nameEq keyEq opsR endR} ->
    {pairs : List (L3R20ActivationPair protocol left right)} ->
    {pathL, pathR : List (Nat, Nat, Nat, Nat, Nat)} ->
    (slot, tag : Nat) -> (paired : L3R20ActivationPair protocol left right) ->
    (0 inLedger : Elem paired pairs) -> L3R20AlignedActivationPath pairs pathL pathR ->
    L3R20AlignedActivationPath pairs
      ((slot, tag, ownerL paired, birthL paired, openingL paired) :: pathL)
      ((slot, tag, ownerR paired, birthR paired, openingR paired) :: pathR)
