module DGamma.L2R20RetireProgress

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R6Iteration
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Alternate pair and exact replayed suffix for a specified checked retire
||| immediately before the root. Both entries are derived by the producer.
public export
record RetirePassageKernel (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root, owner : name)
  (component : Component key value world error) (suffixLength : Nat)
  {source, middle, oldLocalEnd, oldEnd : SystemState name key value world error}
  {oldSuffix : Transitions oldLocalEnd oldEnd}
  (0 crossed : ForeignRetire name key world error value nameEq keyEq root owner source middle)
  (0 suffix : RetireSpine nameEq keyEq root owner suffixLength oldSuffix) where
  constructor MkRetirePassageKernel
  alternatePair : RootRetireSwap name key world error value nameEq keyEq root owner component {oldEnd = oldLocalEnd} crossed
  alternateSuffix : ReplayedRetireSpine name key world error value nameEq keyEq root owner suffixLength
    {current = swappedLocalEnd alternatePair} suffix

||| The positive local move producer. It neither tests a supplied alternate
||| run nor takes a replay oracle; it computes both from the old native pair
||| and the linked source spine of subsequent child Retires.
export
0 constructRetirePassageKernel : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (component : Component key value world error) -> {n : Nat} ->
  {source, middle, oldLocalEnd, oldEnd : SystemState name key value world error} ->
  {oldSuffix : Transitions oldLocalEnd oldEnd} ->
  (crossed : ForeignRetire name key world error value nameEq keyEq root owner source middle) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) middle = Just (OInsertTag, oldLocalEnd)) ->
  (suffix : RetireSpine nameEq keyEq root owner n oldSuffix) ->
  RetirePassageKernel name key world error value nameEq keyEq root owner component n {oldLocalEnd} crossed suffix
constructRetirePassageKernel nameEq keyEq root owner component crossed oldRoot suffix =
  extend (swapForeignRetire nameEq keyEq root owner component crossed oldRoot)
  where
    0 extend : (pair : RootRetireSwap name key world error value nameEq keyEq root owner component {oldEnd = oldLocalEnd} crossed) ->
      RetirePassageKernel name key world error value nameEq keyEq root owner component n {oldLocalEnd} crossed suffix
    extend pair = MkRetirePassageKernel pair (replayRetireSpine nameEq keyEq (swappedLocalEnd pair) suffix
      (swappedLocalEndpoint pair)
      (checkedActionTargetValid nameEq keyEq (ORetire (retiredChild (swappedRetire pair))) (earlyRootState pair)
        (swappedLocalEnd pair) ORetireTag (retireChecked (swappedRetire pair))))
