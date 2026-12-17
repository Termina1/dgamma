module DGamma.R249R189BlocksNoRoot

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Blocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both possible source-block starts lie strictly after BOTH actual root
||| insertions. Read the original tape to rule out root inserts at all their
||| crossing coordinates, without asserting what the selector returned.
public export
0 r249R189BlocksNoRoot :
  (actor : Nat) -> (member : Elem actor [0,1]) ->
  (root : Nat) -> (component : Component R45Key R45Value Unit String) ->
  (offset : Nat) ->
  rawClosingActionAt Nat R45Key Unit String R45Value
    (transitionCount (traceBeforeBlock (decomposedBlock restoredIndependentDecomposition actor member)) + offset)
    (restoredIndependentTrace False) = Just (OInsert root Root component) -> Void
r249R189BlocksNoRoot actor member root component offset read = contradict actor member offset read
  where
    0 past : (later : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value (S (S later)) (restoredIndependentTrace False) = Just (OInsert root Root component) -> Void
    past Z read = case read of Refl impossible
    past (S Z) read = case read of Refl impossible
    past (S (S Z)) read = case read of Refl impossible
    past (S (S (S Z))) read = case read of Refl impossible
    past (S (S (S (S later)))) read = case read of Refl impossible

    0 contradict : (owner : Nat) -> (inOrder : Elem owner [0,1]) -> (localOffset : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value
        (transitionCount (traceBeforeBlock (decomposedBlock restoredIndependentDecomposition owner inOrder)) + localOffset)
        (restoredIndependentTrace False) = Just (OInsert root Root component) -> Void
    contradict Z inOrder localOffset read = past localOffset read
    contradict (S Z) inOrder localOffset read = past (S (S localOffset)) read
    contradict (S (S later)) Here _ _ impossible
    contradict (S (S later)) (There Here) _ _ impossible
    contradict (S (S later)) (There (There remaining)) _ _ = absurd remaining
