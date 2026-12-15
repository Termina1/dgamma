module DGamma.L2R67FivePhaseDispatch

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase

%default total
%unbound_implicits off

||| Dispatch a row from a finite inventory of the same indexed scanner.
||| Every row supplies its own unforcedness witness or phase; this only
||| selects it, and does not produce classifications from ordinals alone.
export
0 finitePhaseDispatch : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b : SystemState name key value world error} -> {run : Transitions a b} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entries : List (RootCatalogEntry name key world error value)) ->
  (selected : RootCatalogEntry name key world error value) -> (0 finite : Elem selected entries) ->
  (0 each : All (\entry => Either (Not (ForcedOnTrace ne ke trail (catalogOrdinal entry)))
    (ForcedRootPhase name key world error value ne ke trail entry)) entries) ->
  (0 force : ForcedOnTrace ne ke trail (catalogOrdinal selected)) ->
  ForcedRootPhase name key world error value ne ke trail selected
finitePhaseDispatch ne ke trail [] selected finite each force = absurd finite
finitePhaseDispatch ne ke trail (_ :: entries) _ Here (atHead :: later) force = case atHead of
  Left reject => absurd (reject force)
  Right phase => phase
finitePhaseDispatch ne ke trail (_ :: entries) selected (There found) (_ :: later) force =
  finitePhaseDispatch ne ke trail entries selected found later force
