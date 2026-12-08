module DGamma.L2R25StableMeasure

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Num
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ArbitraryDistanceBounds
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R23SelectedPhase
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Position in the very catalog emitted by the native scanner, with its
||| complete unprocessed suffix. Each step skips exactly one actual birth.
public export
data CatalogRankCursor : {item : Type} -> List item -> Nat -> List item -> Type where
  CatalogBegin : {item : Type} -> (allItems : List item) -> CatalogRankCursor allItems 0 allItems
  CatalogStep : {item : Type} -> {allItems, remaining : List item} -> {rank : Nat} ->
    (headItem : item) -> CatalogRankCursor allItems rank (headItem :: remaining) -> CatalogRankCursor allItems (S rank) remaining
