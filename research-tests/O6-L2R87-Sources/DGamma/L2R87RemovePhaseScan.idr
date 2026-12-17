module DGamma.L2R87RemovePhaseScan

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldQuietExtension
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R76MixedRemoveRead
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77RemovePrefixTrail
import DGamma.L2R81MixedFourQuietExtension
import DGamma.L2R83PassagePhaseScan
import DGamma.L2R83QuietAtExtendedPrefix
import DGamma.L2R87RemovePassageAt

%default total
%unbound_implicits off

||| Move whole scanner acceptance from the earlier k=4 Root to the later
||| original k=5 Root. Both quiet regions focus at the same four-edge
||| prefix, and the crossed label is the actual non-birth Remove.
export
0 removePhaseScan :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True) ->
  phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True
removePhaseScan {first} {run} {actual} middle checked = case mixedRemoveRead middle of
  (edge ** (exact, label, _)) => transfer edge exact label
  where
    0 transfer : (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle))) ->
      (0 exact : replayedTape (mixedCoreRest middle) = MoreTransitions edge NoTransitions) ->
      (0 label : transitionAction edge = ORemove 5) ->
      phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True
    transfer edge exact label = passagePhaseScan {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} passage
      (focus (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage)))
        (passageOldSplit passage) (oldQuietExtension actual))
      (focus (MoreTransitions (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage)))
        (passageNewSplit passage) (mixedFourQuietExtension middle))
      (removePrefixTrail actual (mixedCut middle)) (originalMacroTrail actual) (mixedPacketTrail middle) nonBirth checked
      where
        0 passage : NativeRootPassage Nat Bool Unit String (\_ => Unit) run (mixedPacketTape middle)
        passage = removePassageAt middle edge exact label

        0 prefixExact : removePairPrefix actual (mixedCut middle) = passagePrefix passage
        prefixExact = Refl

        0 focus : {last : SystemState Nat Bool (\_ => Unit) Unit String} -> {whole : Transitions first last} ->
          (tail : Transitions (passageSource passage) last) ->
          (0 split : appendTransitions (passagePrefix passage) tail = whole) ->
          QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) whole ->
          QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix passage) whole
        focus {whole} tail split quiet = replace
          {p = \prior => QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) prior whole} prefixExact
          (quietAtExtendedPrefix (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)) tail quiet
            (trans (cong (\prior => appendTransitions prior tail) prefixExact) split))

        0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
          Not (ORemove 5 = OInsert actor Root component)
        nonBirth _ _ Refl impossible
