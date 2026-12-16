module DGamma.L2R81QuietOmegaPrefixScan

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R9OrdinalScan
import DGamma.L2R32PrefixCausality
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74QuietExtension
import DGamma.L2R74OmegaReleaseBeforeCut
import DGamma.L2R81RebaseReleaseQuiet

%default total
%unbound_implicits off

||| Equality of the actual unbounded ordinal scan with the prefix scan.
||| A tail hit would be a genuine Remove before the empty prefix, which
||| is impossible; the prepend fold preserves order and multiplicity.
export
0 quietOmegaPrefixScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (seed : Component key value world error) ->
  releaseOrdinalScan ne ke seed full = releaseOrdinalScan ne ke seed base
quietOmegaPrefixScan {name} {key} {world} {error} {value} {ne} {ke} {pivot} {final}
    (MkQuietExtension tail seen Refl quiet) base full seed = trans
  (cong (releaseOrdinalScan ne ke seed) (trans (nativeResearchTapeExact full)
    (sym (nativeResearchTapeExact (appendAvailability base seen))))) (prepend base)
  where
    0 noHits : (slots : List Nat) -> (0 rejects : (slot : Nat) -> Elem slot slots -> Void) -> slots = []
    noHits [] rejects = Refl
    noHits (slot :: rest) rejects = void (rejects slot Here)

    0 emptyScan : releaseOrdinalScan ne ke seed seen = []
    emptyScan = noHits (releaseOrdinalScan ne ke seed seen) (\slot, member =>
      absurd (omegaReleaseBeforeCut ne ke seed NoTransitions tail seen (rebaseReleaseQuiet ne ke seed (quiet seed)) slot member))

    0 prepend : {s : SystemState name key value world error} -> {trail : Transitions s pivot} ->
      (prior : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trail) ->
      releaseOrdinalScan ne ke seed (appendAvailability prior seen) = releaseOrdinalScan ne ke seed prior
    prepend (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) = emptyScan
    prepend (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired _ _ op _ _) _ later) =
      cong (\slots => ordinalAtAction ne ke seed source op ++ map S slots) (prepend later)
