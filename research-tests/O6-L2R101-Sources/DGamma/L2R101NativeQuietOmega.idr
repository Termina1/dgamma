module DGamma.L2R101NativeQuietOmega

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R9OrdinalScan
import DGamma.L2R26WordBirth
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32PrefixCausality
import DGamma.L2R74QuietExtension
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R101NoOrdinalAtQuietGuard

%default total
%unbound_implicits off

||| Native omega equality by structural scan: no ordinal is emitted by a
||| quiet edge, and prefixing the actual native cells keeps order and count.
export
0 nativeQuietOmega : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, pivot, z : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial z} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (seed : Component key value world error) -> releaseOrdinalScan ne ke seed full = releaseOrdinalScan ne ke seed base
nativeQuietOmega {name} {key} {world} {error} {value} {ne} {ke} {initial} {pivot} {z} {past}
    (MkQuietExtension tail seen Refl quiet) base full seed = trans
  (cong (releaseOrdinalScan ne ke seed) (trans (nativeResearchTapeExact full)
    (sym (nativeResearchTapeExact (appendAvailability base seen))))) (prepend base)
  where
    0 silent : {a : SystemState name key value world error} -> (prior : Transitions initial a) -> (later : Transitions a z) ->
      (0 guards : ReleaseQuietCuts ne ke seed prior later) -> releaseOrdinalScan ne ke seed (nativeTrailOfChain later) = []
    silent prior NoTransitions NativeCutEnd = Refl
    silent {a} prior (MoreTransitions (Fired dn dk op tag checked) rest) (NativeCutStep quietHere guards) =
      trans (cong2 (++) (noOrdinalAtQuietGuard ne ke seed a op quietHere)
        (cong (map S) (silent (appendTransitions prior (MoreTransitions (Fired {before = a} dn dk op tag checked) NoTransitions)) rest guards))) Refl

    0 prepend : {a : SystemState name key value world error} -> {front : Transitions a pivot} ->
      (history : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value front) ->
      releaseOrdinalScan ne ke seed (appendAvailability history seen) = releaseOrdinalScan ne ke seed history
    prepend (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) =
      trans (cong (releaseOrdinalScan ne ke seed) (nativeResearchTapeExact seen)) (silent past tail (quiet seed))
    prepend (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired _ _ op _ _) _ later) =
      cong (\slots => ordinalAtAction ne ke seed source op ++ map S slots) (prepend later)
