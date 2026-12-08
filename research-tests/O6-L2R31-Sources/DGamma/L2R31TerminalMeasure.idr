module DGamma.L2R31TerminalMeasure

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R21Episode
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import DGamma.L2R31TerminalCatalog
import DGamma.L2R31EpisodeScan
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical rank in a contiguous root-only route equals its actual
||| catalog position, not merely a lower bound or an assumed target rank.
export
0 rootSpecPhysicalRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (rootSpecCatalog start roots)) ->
  catalogOrdinal entry = start + length (earlierInCatalog member)
rootSpecPhysicalRank start [] entry member = absurd member
rootSpecPhysicalRank start ((root, comp) :: tail) _ Here = sym (plusZeroRightNeutral start)
rootSpecPhysicalRank start ((root, comp) :: tail) entry (There later) =
  trans (rootSpecPhysicalRank (S start) tail entry later) (plusSuccRightSucc start (length (earlierInCatalog later)))

||| The consecutive specification inherits strict physical order before
||| it is used to calculate the target rank in the actual scan.
export
0 rootSpecSlotOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) -> SlotOrder start (rootSpecCatalog start roots)
rootSpecSlotOrder start [] = SlotEnd
rootSpecSlotOrder start ((root, comp) :: tail) = SlotBirth reflexive (rootSpecSlotOrder (S start) tail)
