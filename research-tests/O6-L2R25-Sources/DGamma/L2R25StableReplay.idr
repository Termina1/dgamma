module DGamma.L2R25StableReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupPassage
import DGamma.L2R23TailReplay
import DGamma.L2R25StableSchedule
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Uses a source-owned actual child lookup, independent of the current
||| root choice. A copied delay is still internal for this reason alone.
export
0 stableDelayInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {source, end : SystemState name key value world error} ->
  (step : StableDelay name key world error value ne ke owner eligible source end) ->
  RootOrchestrationStep ne (delayEdge step) -> Void
stableDelayInternal {ne} {owner} {source} step external =
  case trans (sym (rootInputHasNoPhaseOwner ne (delayEdge step) external))
    (rewrite childLookup step in cong phaseParentOwner (childOwned step)) of
    Refl impossible
