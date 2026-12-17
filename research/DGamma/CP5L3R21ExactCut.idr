module DGamma.CP5L3R21ExactCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Total on statically in-range word positions. Return the actual cut
||| and its native generation scan without reducing a Maybe observation.
public export
0 l3r21ExactCut :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  (steps : Nat) -> (origin : L3R15Cursor nameEq keyEq ops end) ->
  (0 enough : LTE steps (length ops)) ->
  (live : GenerationEnvironment Nat ** cut : L3R15Cursor nameEq keyEq (drop steps ops) end **
    L3R17CursorPrefix origin steps live cut)
l3r21ExactCut {nameEq} {keyEq} {ops} {end} steps origin enough =
  replace {p = \at => (live : GenerationEnvironment Nat **
    cut : L3R15Cursor nameEq keyEq (drop steps ops) end ** L3R17CursorPrefix origin at live cut)}
    (plusZeroRightNeutral steps) (go steps origin enough (L3R17PrefixStart origin))
  where
    0 go : {rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {at : Nat} -> {live : GenerationEnvironment Nat} ->
      (fuel : Nat) -> (current : L3R15Cursor nameEq keyEq rest end) ->
      (0 enough : LTE fuel (length rest)) -> L3R17CursorPrefix origin at live current ->
      (last : GenerationEnvironment Nat ** cut : L3R15Cursor nameEq keyEq (drop fuel rest) end **
        L3R17CursorPrefix origin (fuel + at) last cut)
    go {live} 0 current _ scanned = (live ** current ** scanned)
    go {rest = []} (S fuel) current LTEZero scanned impossible
    go {rest = _ :: tail} {at} (S fuel) current (LTESucc enough) scanned =
      replace {p = \site => (last : GenerationEnvironment Nat **
        cut : L3R15Cursor nameEq keyEq (drop fuel tail) end ** L3R17CursorPrefix origin site last cut)}
        (sym (plusSuccRightSucc fuel at)) (go fuel (l3r15PopCursor current) enough (L3R17PrefixNext current scanned))
