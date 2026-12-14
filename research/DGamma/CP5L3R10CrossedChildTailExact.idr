module DGamma.CP5L3R10CrossedChildTailExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationFilter
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R10CheckedSegmentPair
import DGamma.CP5L3R10CheckSegmentPair
import DGamma.CP5L3R10CheckSegmentMask
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10ScanCheckedPrefix
import DGamma.CP5L3R10SegmentMask
import DGamma.CP5L3R10CrossedChildPrefix
import DGamma.CP5L3R10CrossedChildMiddle
import DGamma.CP5L3R10DecideEpisodeRole
import DGamma.CP5L3R10CrossedChildSuffix
import DGamma.CP5L3R10SealSegmentPair
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actor 1 outside-window suffix covers the *entire* remainder on both
||| the original and the intermediate tape. Its generation scan is native.
public export
0 l3r10CrossedChildTailExact : (side : Bool) ->
  (GenerationTraceScan (the (DecEq Nat) %search)
      (nextOrdinal (l3r10CrossedChildMiddle side)) (nextLive (l3r10CrossedChildMiddle side))
      (sourceTail (l3r10CrossedChildMiddle side))
      (nextOrdinal (l3r10CrossedChildSuffix side)) (nextLive (l3r10CrossedChildSuffix side)),
    GenerationActionSubsequence (the (DecEq Nat) %search)
      (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8])
      (nextOrdinal (l3r10CrossedChildMiddle side)) (nextLive (l3r10CrossedChildMiddle side))
      (sourceTail (l3r10CrossedChildMiddle side)) (survivorTail (l3r10CrossedChildMiddle side)))
l3r10CrossedChildTailExact side = choose side
  where
    0 sealed : (selected : Bool) ->
      (0 sourceEmpty : drop 3 (drop 9 (drop 7 (l3r7FixtureWord selected))) = []) ->
      (0 survivorEmpty : drop 3 (drop 2 (drop 7 (l3r9CrossedReplayWord False selected))) = []) ->
      (GenerationTraceScan (the (DecEq Nat) %search)
          (nextOrdinal (l3r10CrossedChildMiddle selected)) (nextLive (l3r10CrossedChildMiddle selected))
          (sourceTail (l3r10CrossedChildMiddle selected))
          (nextOrdinal (l3r10CrossedChildSuffix selected)) (nextLive (l3r10CrossedChildSuffix selected)),
        GenerationActionSubsequence (the (DecEq Nat) %search)
          (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
            (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8])
          (nextOrdinal (l3r10CrossedChildMiddle selected)) (nextLive (l3r10CrossedChildMiddle selected))
          (sourceTail (l3r10CrossedChildMiddle selected)) (survivorTail (l3r10CrossedChildMiddle selected)))
    sealed selected sourceEmpty survivorEmpty = l3r10SealSegmentPair (l3r10CrossedChildSuffix selected)
      (replace {p = \ops => L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) ops
        (sourceTail (l3r10CrossedChildSuffix selected))} sourceEmpty
        (sourceRemainderWord (l3r10CrossedChildSuffix selected)))
      (replace {p = \ops => L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) ops
        (survivorTail (l3r10CrossedChildSuffix selected))} survivorEmpty
        (survivorRemainderWord (l3r10CrossedChildSuffix selected)))

    0 choose : (selected : Bool) ->
      (GenerationTraceScan (the (DecEq Nat) %search)
          (nextOrdinal (l3r10CrossedChildMiddle selected)) (nextLive (l3r10CrossedChildMiddle selected))
          (sourceTail (l3r10CrossedChildMiddle selected))
          (nextOrdinal (l3r10CrossedChildSuffix selected)) (nextLive (l3r10CrossedChildSuffix selected)),
        GenerationActionSubsequence (the (DecEq Nat) %search)
          (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
            (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8])
          (nextOrdinal (l3r10CrossedChildMiddle selected)) (nextLive (l3r10CrossedChildMiddle selected))
          (sourceTail (l3r10CrossedChildMiddle selected)) (survivorTail (l3r10CrossedChildMiddle selected)))
    choose False = sealed False Refl Refl
    choose True = sealed True Refl Refl
