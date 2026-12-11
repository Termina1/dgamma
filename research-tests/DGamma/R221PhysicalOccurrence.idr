module DGamma.R221PhysicalOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import Data.Fin
import Data.Nat

%default total
%unbound_implicits off

||| Turn the physical coordinate of an actual occurrence into a bounded slot.
||| The bound comes from a successful read on the very same trace.
export
0 r221OccurrenceFin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {action : Action name key value world error} ->
  (trace : Transitions first last) ->
  (occurrence : LocatedActionOccurrence action trace) ->
  (slot : Fin (transitionCount trace) ** finToNat slot = locatedActionOrdinal occurrence)
r221OccurrenceFin {name} {key} {world} {error} {value} {action} trace occurrence =
  boundToSlot (locatedActionOrdinal occurrence)
    (observedActionPositionBound name key world error value trace (locatedActionOrdinal occurrence) action
      (rawClosingActionAtLocated name key world error value trace action occurrence))
  where
    0 boundToSlot : {bound : Nat} -> (point : Nat) -> (0 fit : LT point bound) ->
      (slot : Fin bound ** finToNat slot = point)
    boundToSlot Z (LTESucc under) = (FZ ** Refl)
    boundToSlot (S point) (LTESucc under) = case boundToSlot point under of
      (slot ** exact) => (FS slot ** cong S exact)
