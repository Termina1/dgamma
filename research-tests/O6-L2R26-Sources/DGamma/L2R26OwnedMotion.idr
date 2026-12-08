module DGamma.L2R26OwnedMotion

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupPassage
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableReplay
import DGamma.L2R24CursorCuts
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native cut frames from the producer of a child-Retire/root-insert square.
||| Both frames use the same physical ordinal and preserve the original lookup.
public export
record OwnedRetirePair (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name)
  {initial, leftEnd, rightEnd : SystemState name key value world error}
  (left : Transitions initial leftEnd) (right : Transitions initial rightEnd) where
  constructor MkOwnedRetirePair
  selectedRoot : name
  selectedComponent : Component key value world error
  selectedSlot : Nat
  originalFrame : CursorCross name key world error value ne ke selectedRoot owner selectedComponent left selectedSlot
  reachedFrame : CursorBirth name key world error value ne ke selectedRoot selectedComponent right selectedSlot

||| Move the very same witnessed native cuts under a checked common prefix.
export
0 prefixOwnedRetirePair : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {initial, start, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  (pre : Transitions initial start) -> OwnedRetirePair name key world error value ne ke owner left right ->
  OwnedRetirePair name key world error value ne ke owner (appendTransitions pre left) (appendTransitions pre right)
prefixOwnedRetirePair pre (MkOwnedRetirePair root comp slot oldFrame newFrame) =
  MkOwnedRetirePair root comp (transitionCount pre + slot) (prefixCursorCross pre oldFrame) (prefixCursorBirth pre newFrame)
