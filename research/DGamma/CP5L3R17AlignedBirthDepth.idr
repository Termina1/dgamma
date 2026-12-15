module DGamma.CP5L3R17AlignedBirthDepth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the two parent chains to their external anchor. The number of
||| generated parent hops is bounded by both physical birth ordinals.
public export
0 l3r17AlignedBirthDepth :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {originL : L3R15Cursor nameEq keyEq opsL endL} ->
  {originR : L3R15Cursor nameEq keyEq opsR endR} ->
  {nameL, nameR, siteL, siteR : Nat} ->
  {componentL, componentR : Component Void (const Unit) Unit Void} ->
  {left : L3R17Birth protocol originL nameL siteL componentL} ->
  {right : L3R17Birth protocol originR nameR siteR componentR} ->
  L3R17AlignedBirth left right -> (hops : Nat ** (LTE hops siteL, LTE hops siteR))
l3r17AlignedBirthDepth (L3R17AlignExternal _ _) = (Z ** (LTEZero, LTEZero))
l3r17AlignedBirthDepth (L3R17AlignGenerated left right _ _ parents) = case l3r17AlignedBirthDepth parents of
  (hops ** (boundL, boundR)) => (S hops **
    (compose (LTESucc boundL) (parentBornEarlier left), compose (LTESucc boundR) (parentBornEarlier right)))
  where
    0 compose : {a, b, c : Nat} -> LTE a b -> LTE b c -> LTE a c
    compose LTEZero _ = LTEZero
    compose (LTESucc first) (LTESucc second) = LTESucc (compose first second)
