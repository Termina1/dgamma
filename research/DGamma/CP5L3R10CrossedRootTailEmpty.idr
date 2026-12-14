module DGamma.CP5L3R10CrossedRootTailEmpty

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
import DGamma.CP5L3R10CrossedRootPrefix
import DGamma.CP5L3R10CrossedRootMiddle
import DGamma.CP5L3R10DecideEpisodeRole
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

||| Root Unload exhausts the checked intermediate and the single retained
||| Retire exhausts the corresponding checked terminal remainder. The
||| after-window generation scan and deletion witness are both truly empty.
public export
0 l3r10CrossedRootTailEmpty : (side : Bool) ->
  (GenerationTraceScan (the (DecEq Nat) %search)
      (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
      (sourceTail (l3r10CrossedRootMiddle side))
      (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side)),
    GenerationActionSubsequence (the (DecEq Nat) %search)
      (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
      (sourceTail (l3r10CrossedRootMiddle side)) (survivorTail (l3r10CrossedRootMiddle side)))
l3r10CrossedRootTailEmpty side = choose side
  where
    0 consume : {a, b, c, d : SystemState Nat Void (const Unit) Unit Void} ->
      {source : Transitions a b} -> {survivor : Transitions c d} ->
      (site : Nat) -> (live : GenerationEnvironment Nat) ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) [] source ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) [] survivor ->
      (GenerationTraceScan (the (DecEq Nat) %search) site live source site live,
        GenerationActionSubsequence (the (DecEq Nat) %search)
          (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
            (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
          site live source survivor)
    consume site live L3R7CheckedEnd L3R7CheckedEnd = (GenerationTraceScanEnd, GenerationActionSubsequenceEnd)

    0 sealed : (side : Bool) ->
      (0 sourceEmpty : drop 11 (drop 1 (l3r9CrossedReplayWord False side)) = []) ->
      (0 survivorEmpty : drop 1 (drop 1 (l3r9CrossedReplayWord True side)) = []) ->
      (GenerationTraceScan (the (DecEq Nat) %search)
            (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
            (sourceTail (l3r10CrossedRootMiddle side))
            (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side)),
          GenerationActionSubsequence (the (DecEq Nat) %search)
            (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
              (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
            (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
            (sourceTail (l3r10CrossedRootMiddle side)) (survivorTail (l3r10CrossedRootMiddle side)))
    sealed side sourceEmpty survivorEmpty = consume
      {a = sourceCut (l3r10CrossedRootMiddle side)} {b = DPair.fst (l3r9CrossedProjectedReplay False side)}
      {c = survivorCut (l3r10CrossedRootMiddle side)} {d = DPair.fst (l3r9CrossedProjectedReplay True side)}
      {source = sourceTail (l3r10CrossedRootMiddle side)} {survivor = survivorTail (l3r10CrossedRootMiddle side)}
      (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
      (replace {p = \ops => L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) ops
        (sourceTail (l3r10CrossedRootMiddle side))} sourceEmpty (sourceRemainderWord (l3r10CrossedRootMiddle side)))
      (replace {p = \ops => L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) ops
        (survivorTail (l3r10CrossedRootMiddle side))} survivorEmpty (survivorRemainderWord (l3r10CrossedRootMiddle side)))

    0 choose : (side : Bool) ->
      (GenerationTraceScan (the (DecEq Nat) %search)
            (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
            (sourceTail (l3r10CrossedRootMiddle side))
            (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side)),
          GenerationActionSubsequence (the (DecEq Nat) %search)
            (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
              (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
            (nextOrdinal (l3r10CrossedRootMiddle side)) (nextLive (l3r10CrossedRootMiddle side))
            (sourceTail (l3r10CrossedRootMiddle side)) (survivorTail (l3r10CrossedRootMiddle side)))
    choose False = sealed False Refl Refl
    choose True = sealed True Refl Refl
