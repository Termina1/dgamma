module DGamma.CP5L3R10CrossedRootMiddle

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
import DGamma.CP5L3R10DecideEpisodeRole
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root deletion's actual window on the intermediate tapes. Only the
||| root retirement is kept, at intermediate site 9 (original site 16).
public export
0 l3r10CrossedRootMiddle : (order : Bool) ->
  L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) 0 [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
    (nextOrdinal (l3r10CrossedRootPrefix order)) (nextLive (l3r10CrossedRootPrefix order)) 11 1
    (drop 1 (l3r9CrossedReplayWord False order)) (drop 1 (l3r9CrossedReplayWord True order))
    (sourceTail (l3r10CrossedRootPrefix order)) (survivorTail (l3r10CrossedRootPrefix order))
l3r10CrossedRootMiddle order = chosen order
  where
    mask : (side : Bool) -> L3R10SegmentMask (take 11 (drop 1 (l3r9CrossedReplayWord False side)))
      (take 1 (drop 1 (l3r9CrossedReplayWord True side)))
    mask False = L3R10Drop (LBegin 0) $ L3R10Drop (OInsert 1 (ChildOf 0) (l3r7FixtureComponent 1)) $
      L3R10Drop (LAdvance 0) $ L3R10Drop (OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2)) $
      L3R10Drop (LAdvance 0) $ L3R10Drop (LAdvance 0) $ L3R10Drop (ORetire 1) $ L3R10Drop (ORetire 2) $
      L3R10Keep (ORetire 0) $ L3R10Drop (LLeave 0) $ L3R10Drop (LUnload 0) L3R10MaskEnd
    mask True = L3R10Drop (LBegin 0) $ L3R10Drop (OInsert 1 (ChildOf 0) (l3r7FixtureComponent 1)) $
      L3R10Drop (LAdvance 0) $ L3R10Drop (OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2)) $
      L3R10Drop (LAdvance 0) $ L3R10Drop (LAdvance 0) $ L3R10Drop (ORetire 2) $ L3R10Drop (ORetire 1) $
      L3R10Keep (ORetire 0) $ L3R10Drop (LLeave 0) $ L3R10Drop (LUnload 0) L3R10MaskEnd

    0 observe : (side : Bool) -> Maybe (L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 0 [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      (nextOrdinal (l3r10CrossedRootPrefix side)) (nextLive (l3r10CrossedRootPrefix side)) 11 1
      (drop 1 (l3r9CrossedReplayWord False side)) (drop 1 (l3r9CrossedReplayWord True side))
      (sourceTail (l3r10CrossedRootPrefix side)) (survivorTail (l3r10CrossedRootPrefix side)))
    observe side = l3r10CheckSegmentPair
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {sourceFirst = sourceCut (l3r10CrossedRootPrefix side)} {survivorFirst = survivorCut (l3r10CrossedRootPrefix side)}
      {sourceEnd = DPair.fst (l3r9CrossedProjectedReplay False side)} {survivorEnd = DPair.fst (l3r9CrossedProjectedReplay True side)}
      {sourceOps = drop 1 (l3r9CrossedReplayWord False side)} {survivorOps = drop 1 (l3r9CrossedReplayWord True side)}
      {source = sourceTail (l3r10CrossedRootPrefix side)} {survivor = survivorTail (l3r10CrossedRootPrefix side)}
      (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 0 [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      (l3r10DecideEpisodeRole (the (DecEq Nat) %search) 0 [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      (nextOrdinal (l3r10CrossedRootPrefix side)) (nextLive (l3r10CrossedRootPrefix side)) 11 1 (mask side)
      (sourceRemainderWord (l3r10CrossedRootPrefix side)) (survivorRemainderWord (l3r10CrossedRootPrefix side))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) -> L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 0 [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      (nextOrdinal (l3r10CrossedRootPrefix side)) (nextLive (l3r10CrossedRootPrefix side)) 11 1
      (drop 1 (l3r9CrossedReplayWord False side)) (drop 1 (l3r9CrossedReplayWord True side))
      (sourceTail (l3r10CrossedRootPrefix side)) (survivorTail (l3r10CrossedRootPrefix side))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
