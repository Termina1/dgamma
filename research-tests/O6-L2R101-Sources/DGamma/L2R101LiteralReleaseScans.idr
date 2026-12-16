module DGamma.L2R101LiteralReleaseScans

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101NativeOmegaBound
import DGamma.L2R101NativeQuietOmega

%default total
%unbound_implicits off

||| The actual old/reached scans agree with the common prefix, including
||| order and multiplicity. An omega hit on either is strictly pre-cut.
export
0 literalReleaseScans : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (original : Transitions a z) ->
  {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  {0 birth : LocatedActionOccurrence (OInsert root Root moving) original} -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  (0 oldQuiet : QuietExtension ne ke (cutPrefix cut) original) ->
  (0 newQuiet : QuietExtension ne ke (cutPrefix cut) (reachedWholeTape cut run)) ->
  (seed : Component Bool (\_ => Unit) Unit String) -> (offset, bound : Nat) ->
  (scanReleaseOrdinals ne ke seed offset bound (nativeTrailOfChain original) =
      scanReleaseOrdinals ne ke seed offset bound (nativeTrailOfChain (cutPrefix cut)),
   scanReleaseOrdinals ne ke seed offset bound (nativeTrailOfChain (reachedWholeTape cut run)) =
      scanReleaseOrdinals ne ke seed offset bound (nativeTrailOfChain (cutPrefix cut)),
   releaseOrdinalScan ne ke seed (nativeTrailOfChain original) = releaseOrdinalScan ne ke seed (nativeTrailOfChain (cutPrefix cut)),
   releaseOrdinalScan ne ke seed (nativeTrailOfChain (reachedWholeTape cut run)) = releaseOrdinalScan ne ke seed (nativeTrailOfChain (cutPrefix cut)),
   (slot : Nat) -> (0 hit : Elem slot (releaseOrdinalScan ne ke seed (nativeTrailOfChain original))) -> LT slot ordinal,
   (slot : Nat) -> (0 hit : Elem slot (releaseOrdinalScan ne ke seed (nativeTrailOfChain (reachedWholeTape cut run)))) -> LT slot ordinal)
literalReleaseScans ne ke original cut run oldQuiet newQuiet seed offset bound =
  (quietPrefixReleaseScan oldQuiet (nativeTrailOfChain (cutPrefix cut)) (nativeTrailOfChain original) seed offset bound,
   quietPrefixReleaseScan newQuiet (nativeTrailOfChain (cutPrefix cut)) (nativeTrailOfChain (reachedWholeTape cut run)) seed offset bound,
   nativeQuietOmega oldQuiet (nativeTrailOfChain (cutPrefix cut)) (nativeTrailOfChain original) seed,
   nativeQuietOmega newQuiet (nativeTrailOfChain (cutPrefix cut)) (nativeTrailOfChain (reachedWholeTape cut run)) seed,
   \slot, hit => replace {p = LT slot} (cutCount cut)
     (nativeOmegaBound ne ke seed (nativeTrailOfChain (cutPrefix cut)) slot
       (replace {p = Elem slot} (nativeQuietOmega oldQuiet (nativeTrailOfChain (cutPrefix cut)) (nativeTrailOfChain original) seed) hit)),
   \slot, hit => replace {p = LT slot} (cutCount cut)
     (nativeOmegaBound ne ke seed (nativeTrailOfChain (cutPrefix cut)) slot
       (replace {p = Elem slot} (nativeQuietOmega newQuiet (nativeTrailOfChain (cutPrefix cut))
         (nativeTrailOfChain (reachedWholeTape cut run)) seed) hit)))
