module DGamma.L2R88QuietPhaseScanFromPrefix

import Prelude.Interfaces
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R74QuietExtension
import DGamma.L2R83AllFromMembers
import DGamma.L2R88PrefixAttainedPhases
import DGamma.L2R88PrefixPhaseRow

%default total
%unbound_implicits off

||| Produce the original executable whole all/any scanner check on a
||| quiet extension. Only the phase guards at attained slots are supplied;
||| both the whole inventory and all anchor/seed/cap checks are recovered.
export
0 quietPhaseScanFromPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, cut, final : SystemState name key value world error} ->
  {past : Transitions first cut} -> {run : Transitions first final} ->
  (region : QuietExtension ne ke past run) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (0 phases : PrefixAttainedPhases ne ke base (scanRootCatalog 0 whole)) ->
  phaseScanOk ne ke whole = True
quietPhaseScanFromPrefix {ne} {ke} region base whole phases =
  allFromMembers (\entry => maybe True (\anchor => anchor <= catalogOrdinal entry &&
      any (phaseAnchorSeedCheck ne ke whole entry anchor) (scanRootCatalog 0 whole))
      (anchorOf ne ke whole (catalogOrdinal entry))) (scanRootCatalog 0 whole)
    (\entry, member => prefixPhaseRow region base whole phases entry member
      (anchorOf ne ke whole (catalogOrdinal entry)) Refl)
