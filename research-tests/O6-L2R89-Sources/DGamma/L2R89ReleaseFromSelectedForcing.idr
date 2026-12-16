module DGamma.L2R89ReleaseFromSelectedForcing

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldQuietExtension
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R87RestoredPrefixRelease
import DGamma.L2R88PrefixInventoryAnchor
import DGamma.L2R88PrefixMaximumSeed
import DGamma.L2R88QuietInventoryAnchor
import DGamma.L2R89ReleaseFromOldSeed
import DGamma.L2R89SelectedOldForcedAnchor

%default total
%unbound_implicits off

||| Produce the R87 license from selected original forcing alone. The
||| prefix maximum is taken over the OLD ordered inventory at the OLD cut;
||| its attaining seed, not a supplied release number, gives the license.
export
0 releaseFromSelectedForcing :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (transitionCount (passagePrefix (reachedPassage actual)) + 5)) ->
  RestoredPrefixRelease actual
releaseFromSelectedForcing actual forced = case selectedOldForcedAnchor actual forced of
  (anchor ** (_, attained)) => case prefixMaximumSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passagePrefixTrail (reachedPassage actual)) (scanRootCatalog 0 (originalMacroTrail actual))
      (transitionCount (passagePrefix (reachedPassage actual)) + 5) anchor
      (trans (sym (quietInventoryAnchor (oldQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
        (originalMacroTrail actual) (transitionCount (passagePrefix (reachedPassage actual)) + 5))) attained) of
    (_, _, (seed ** (member, eligible, bounded, _))) =>
      releaseFromOldSeed actual seed member eligible (pred anchor) bounded
