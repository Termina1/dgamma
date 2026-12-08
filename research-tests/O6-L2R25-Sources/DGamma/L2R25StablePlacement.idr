module DGamma.L2R25StablePlacement

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7PlacedCoverage
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23SelectedPhase
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R24CompactPlacement
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The compact suffix is genuinely internal. A zero birth index alone
||| is not a guard oracle: the remaining indexed constructor is Retire.
export
0 noLifecycleInStableDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> StableSchedule ne ke owner eligible base 0 trace -> NoLifecycleBy owner trace
noLifecycleInStableDelays (StableEnd state) = NoLifecycleByEnd
noLifecycleInStableDelays (StableWait {rest} edge later) = NoLifecycleByStep (delayEdge edge) rest
  (\isLife => absurd (the (False = True) isLife)) (noLifecycleInStableDelays later)

export
0 noCatalogInStableDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> (run : StableSchedule ne ke owner eligible base 0 trace) ->
  (offset : Nat) -> scanRootCatalog offset (observedGroupTrail (observeStableSchedule run)) = []
noCatalogInStableDelays {name} {key} {world} {error} {value} {ne} {ke} {owner} {eligible} {initial} {boundary} {history} {base} {trace} run offset =
  trans (catalogFromNativeLabels offset (observedGroupTrail (observeStableSchedule run)))
    (trans (cong (labelCatalog offset) (trailChainWord (observedGroupTrail (observeStableSchedule run)))) (none run offset))
  where
    0 none : {start, end : SystemState name key value world error} -> {tail : Transitions start end} ->
      StableSchedule ne ke owner eligible base 0 tail -> (slot : Nat) -> labelCatalog slot (chainWord tail) = []
    none (StableEnd state) slot = Refl
    none (StableWait edge later) slot = none later (S slot)
