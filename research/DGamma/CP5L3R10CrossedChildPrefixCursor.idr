module DGamma.CP5L3R10CrossedChildPrefixCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationFilter
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R10CheckedSegmentPair
import DGamma.CP5L3R10CheckSegmentPair
import DGamma.CP5L3R10CheckSegmentMask
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10ScanCheckedPrefix
import DGamma.CP5L3R10SegmentMask
import DGamma.CP5L3R10CrossedChildPrefix
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read back the source-generation cursor of the actual first paired cut.
||| The selected grandchild is not live before actor 1's opening.
export
0 l3r10CrossedChildPrefixCursor : (order : Bool) ->
  ( nextOrdinal (l3r10CrossedChildPrefix order) = 7,
    lookupCurrentGeneration @{the (DecEq Nat) %search} 0 (nextLive (l3r10CrossedChildPrefix order)) = Just (MkRegistrationGeneration 0 0),
    lookupCurrentGeneration @{the (DecEq Nat) %search} 1 (nextLive (l3r10CrossedChildPrefix order)) = Just (MkRegistrationGeneration 1 2),
    lookupCurrentGeneration @{the (DecEq Nat) %search} 2 (nextLive (l3r10CrossedChildPrefix order)) = Just (MkRegistrationGeneration 2 4),
    lookupCurrentGeneration @{the (DecEq Nat) %search} 3 (nextLive (l3r10CrossedChildPrefix order)) = Nothing)
l3r10CrossedChildPrefixCursor False = (Refl, Refl, Refl, Refl, Refl)
l3r10CrossedChildPrefixCursor True = (Refl, Refl, Refl, Refl, Refl)
