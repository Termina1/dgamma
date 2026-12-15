module DGamma.CP5L3R20ActivationLedgers

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R20ActivationPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Assign a fresh class to each certified pair in this finite roster.
||| The class is neither the physical Begin nor the local episode number.
||| An input that repeats a local anchor is still rejected by R18's
||| resolver; enumeration alone does not establish roster coverage.
public export
l3r20ActivationLedgers :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} ->
  {right : L3R15Cursor nameEq keyEq opsR endR} ->
  List (L3R20ActivationPair protocol left right) ->
  (List (Nat, Nat, Nat, Nat), List (Nat, Nat, Nat, Nat))
l3r20ActivationLedgers {protocol} {left} {right} = label Z
  where
    label : Nat -> List (L3R20ActivationPair protocol left right) ->
      (List (Nat, Nat, Nat, Nat), List (Nat, Nat, Nat, Nat))
    label _ [] = ([], [])
    label next (entry :: rest) = case label (S next) rest of
      (leftRows, rightRows) =>
        ((ownerL entry, birthL entry, openingL entry, next) :: leftRows,
         (ownerR entry, birthR entry, openingR entry, next) :: rightRows)
