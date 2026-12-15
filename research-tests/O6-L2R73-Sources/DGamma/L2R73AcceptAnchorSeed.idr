module DGamma.L2R73AcceptAnchorSeed

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R7ObservedAny
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Eliminate the real outer all at this catalog member, then the inner
||| any at its observed anchor. Never substitute the queried root as seed.
export
acceptAnchorSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (0 checked : phaseScanOk ne ke trail = True) -> (anchor : Nat) ->
  (0 observed : anchorOf ne ke trail (catalogOrdinal entry) = Just anchor) ->
  AcceptedAnchorSeed ne ke trail entry
acceptAnchorSeed ne ke trail entry member checked anchor observed =
  case anyHitObserved (phaseAnchorSeedCheck ne ke trail entry anchor) (scanRootCatalog 0 trail)
    (any (phaseAnchorSeedCheck ne ke trail entry anchor) (scanRootCatalog 0 trail)) Refl
    (boolAndRight (anchor <= catalogOrdinal entry)
      (any (phaseAnchorSeedCheck ne ke trail entry anchor) (scanRootCatalog 0 trail))
      (replace {p = \read => maybe True (\cut => cut <= catalogOrdinal entry &&
        any (phaseAnchorSeedCheck ne ke trail entry cut) (scanRootCatalog 0 trail)) read = True}
        observed (phaseScanEntryAccepted ne ke trail entry member checked))) of
    MkAnyHit seed inCatalog accepted => MkAcceptedAnchorSeed checked member anchor observed seed inCatalog accepted
