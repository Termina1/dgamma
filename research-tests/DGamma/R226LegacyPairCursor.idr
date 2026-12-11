module DGamma.R226LegacyPairCursor

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R224LegacySyntax
import DGamma.R226TwoWindowDecomposition
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| This is an actor-order restriction only; it imposes no physical trace size.
public export
swapOnlyPair : {name : Type} -> (left, right : name) -> Not (left = right) ->
  AdjacentActorOrderSwap name [left, right] [right, left]
swapOnlyPair left right distinct = MkAdjacentActorOrderSwap [] left right [] Refl Refl distinct
