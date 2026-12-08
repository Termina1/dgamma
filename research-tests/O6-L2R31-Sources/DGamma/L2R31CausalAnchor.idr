module DGamma.L2R31CausalAnchor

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
import DGamma.L2R7CatalogBirth
import DGamma.L2R13PhaseEntry
import DGamma.L2R23SelectedMaximum
import DGamma.L2R27ReleaseMaximum
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual fold cannot put an exclusive cut after a strict common cap.
export
0 boundedExclusiveMaximum : (cap : Nat) -> (items : List Nat) ->
  (0 each : (n : Nat) -> (0 present : Elem n items) -> LT n cap) ->
  (cut : Nat) -> (0 exact : lastReleaseCut items = Just cut) -> LTE cut cap
boundedExclusiveMaximum cap items each cut exact =
  case phaseMaximumIndex items cut exact of
    (hit, exclusive) => replace {p = \val => LTE val cap} exclusive (each (pred cut) hit)
