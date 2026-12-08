module DGamma.L2R23SelectedPhase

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
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R11WordInventory
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrail
import DGamma.L2R16AnchorTrace
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R20RetireScans
import DGamma.L2R21AlignedBarrier
import DGamma.L2R22Admitted
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Once the release scanner's physical bound is reached, even an actual
||| subsequent Remove is outside the observation window.
export
0 releaseScanPastBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 enough : LTE bound offset) -> scanReleaseOrdinals ne ke comp offset bound trail = []
releaseScanPastBound ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) enough = Refl
releaseScanPastBound ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired d1 d2 action tag ok) rest tail) enough =
  rewrite noEarlier bound offset enough in releaseScanPastBound ne ke comp (S offset) bound tail (lteSuccRight enough)
  where
    0 noEarlier : (lower, upper : Nat) -> (0 order : LTE lower upper) -> (upper < lower) = False
    noEarlier Z Z order = Refl
    noEarlier Z (S upper) order = Refl
    noEarlier (S lower) Z order = absurd order
    noEarlier (S lower) (S upper) (LTESucc order) = noEarlier lower upper order
