module DGamma.CP5L3R37ExactDemandFromR18

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactPairFromR18
import DGamma.CP5L3R32LocatedGeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Adapt one direction. The resolved current birth authenticates ownership
||| of an arbitrary queried stamp; R18 supplies both actual generated sites.
public export
0 l3r37ExactDemandFromR18 :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} -> {right : L3R15Cursor nameEq keyEq opsR endR} ->
  {liveL, liveR : GenerationEnvironment Nat} ->
  {discarded : List (RegistrationGeneration Nat)} -> {image : Nat -> Nat} ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start endL)
    (cutState left ** cutTape left)) = (firstL ** tapeL) ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start endR)
    (cutState right ** cutTape right)) = (firstR ** tapeR) ->
  ((child : Nat) -> (stamp : RegistrationGeneration Nat) ->
    lookupCurrentGeneration @{nameEq} child liveL = Just stamp ->
    CurrentGenerationBirth Nat Void Unit Void (const Unit) tapeL child stamp) ->
  L3R18ResidentBirthDemand protocol left right liveL liveR discarded image ->
  L3R37ExactBirthDemand nameEq keyEq tapeL tapeR liveL liveR discarded image
l3r37ExactDemandFromR18 {nameEq} {tapeL} {tapeR} {liveR} {image}
    leftExact rightExact recover demand actor stamp found cell present parent generated ordinary =
  case recover actor stamp found of
    MkCurrentGenerationBirth _ _ located precise =>
      replace {p = \observed => L3R37ExactBirthPair nameEq tapeL tapeR
        liveR actor (image actor) observed} (sym precise)
        (l3r37ExactPairFromR18 leftExact rightExact
          (demand actor (locatedActionOrdinal located) parent cell
            (trans found (cong Just precise)) present generated ordinary))
