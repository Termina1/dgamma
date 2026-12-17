module DGamma.L2R113SamePayloadHalt

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R112NativeInput
import DGamma.L2R113PayloadHalt

%default total
%unbound_implicits off

||| Equality of what was observed, not equality of the site or absence
||| proofs: both skipped the trial, or both observed the exact same
||| refusal at the same physical request coordinate.
public export
0 SamePayloadHalt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 terminal : NativeInput initialName initialKey initial} ->
  (0 before, after : PayloadHalt ne ke owner child terminal) -> Type
SamePayloadHalt (HaltWithoutTrial _) (HaltWithoutTrial _) = Unit
SamePayloadHalt (HaltWithoutTrial _) (HaltAtRefusal _ _ _ _ _) = Void
SamePayloadHalt (HaltAtRefusal _ _ _ _ _) (HaltWithoutTrial _) = Void
SamePayloadHalt {ne} {ke} {initialName} {initialKey} {owner} {child} {terminal}
    (HaltAtRefusal j _ left _ _) (HaltAtRefusal k _ right _ _) =
  (same : j = k **
    replace {p = \at => RequestedPayloadResult ne ke initialName initialKey owner child (availability terminal) (at + 5)} same left = right)
