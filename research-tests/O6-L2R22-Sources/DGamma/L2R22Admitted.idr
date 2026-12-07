module DGamma.L2R22Admitted

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5CurrentCut
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R11WordInventory
import DGamma.L2R18NativePassage
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native word observation depends on the indexed transition chain, not
||| on how its snapshots were appended or parenthesized.
export
0 trailObservesIndexedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  nativeActionWord trail = replayActionWord trace
trailObservesIndexedWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
trailObservesIndexedWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state (Fired ne ke action tag checked) rest tail) =
  cong (action ::) (trailObservesIndexedWord tail)
