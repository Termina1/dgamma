module DGamma.L2R32QuietReachedCapital

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32WholeForcedFamily
import DGamma.L2R32WholeDistance
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared pack with a true phase function for the whole catalog, the
||| actual structural tail, and the complete old scalar. Distinct from
||| semantic endpoint quietness and an old iteration result.
public export
record QuietPrefixReachedPhases (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (roots : List (name, Component key value world error))
  {initial, final : SystemState name key value world error} (run : Transitions initial final) (anchor : Nat) where
  constructor MkQuietPrefixReachedPhases
  reachedTape : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run
  0 reachedWholeForcedFamily : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 reachedTape)) ->
    (0 forced : ForcedOnTrace ne ke reachedTape (catalogOrdinal entry)) -> ForcedRootPhase name key world error value ne ke reachedTape entry
  0 reachedTerminalPhase : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (rootSpecCatalog anchor roots)) -> ForcedRootPhase name key world error value ne ke reachedTape entry
  0 reachedTotalZero : totalDistance ne ke reachedTape = 0
