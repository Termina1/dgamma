module DGamma.L2R74QuietOmegaConfinement

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R9OrdinalScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74QuietExtension
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74OmegaReleaseBeforeCut

%default total
%unbound_implicits off

||| Apply on the actual R72 old and restored trails through their exact
||| split witnesses. In particular every positively checked R73 seed
||| release lies in the shared physical prefix (not in the crossed core).
export
0 quietOmegaConfinement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (seed : Component key value world error) -> (slot : Nat) ->
  (0 member : Elem slot (releaseOrdinalScan ne ke seed trail)) -> LT slot (transitionCount past)
quietOmegaConfinement {ne} {ke} {past} (MkQuietExtension tail _ Refl quiet) trail seed slot member =
  omegaReleaseBeforeCut ne ke seed past tail trail (quiet seed) slot member
