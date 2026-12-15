module DGamma.R272ReadPhysicalFinish

import Data.List
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R259PhysicalWord
import DGamma.R261AdvancePrefix

%default total
%unbound_implicits off

||| Follow the observed Iter cells to their actual terminal Finish.
||| The source grammar chooses the final slot, not a matching-label scan.
public export
0 r272ReadPhysicalFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {initial, final, start, end : SystemState name key value world error} ->
  {target : Transitions initial final} -> {body : Transitions start end} ->
  {at : Nat} -> {word : List (Action name key value world error, RuleTag)} ->
  R261AdvancePrefix owner body word -> R259PhysicalWord target at word ->
  (finishAt : Nat ** (LTE at finishAt, S finishAt = at + length word,
    R239MeasuredSite (LAdvance owner) LFinishTag finishAt target))
r272ReadPhysicalFinish {at} (R261PrefixFinish _ _ _ _) (R259PhysicalCons finish R259PhysicalNil) =
  (at ** (reflexive, trans (cong S (sym (plusZeroRightNeutral at))) (plusSuccRightSucc at Z), finish))
r272ReadPhysicalFinish {at} (R261PrefixIter {word = later} _ _ _ _ leading) (R259PhysicalCons _ tail) =
  case r272ReadPhysicalFinish leading tail of
    (stop ** (lower, upper, finish)) =>
      (stop ** (transitive (lteSuccRight reflexive) lower, trans upper (plusSuccRightSucc at (length later)), finish))
