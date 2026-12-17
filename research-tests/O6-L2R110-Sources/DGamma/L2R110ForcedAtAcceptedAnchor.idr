module DGamma.L2R110ForcedAtAcceptedAnchor

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R7ObservedAny
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R14PhaseSeed

%default total
%unbound_implicits off

||| An accepted native anchor exposes an actual earlier-or-equal key
||| seed. Recover the independent inductive forcing proof at this row.
export
0 forcedAtAcceptedAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (row : RootCatalogEntry name key world error value) -> (anchor : Nat) ->
  (0 read : anchorOf ne ke trail (catalogOrdinal row) = Just anchor) ->
  (0 member : Elem row (scanRootCatalog 0 trail)) ->
  (0 accepted : phaseScanOk ne ke trail = True) -> ForcedOnTrace ne ke trail (catalogOrdinal row)
forcedAtAcceptedAnchor ne ke trail row anchor read member accepted =
  case phaseSeedAtAnchor ne ke trail row anchor read member accepted of
    MkAnyHit seed hit checked => case phaseSeedAcceptedParts ne ke trail row seed anchor checked of
      (ordered, keySeed, _, _) => forcedSeedBeforeObserved (catalogOrdinal seed) (catalogOrdinal row)
        (isLT (catalogOrdinal seed) (catalogOrdinal row)) Refl ordered
        (DGamma.L2R3ForcedClosure.KeyForces (elemMap catalogOrdinal hit) keySeed)
        (elemMap catalogOrdinal member)
