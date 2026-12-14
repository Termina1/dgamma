module DGamma.CP5L3R10CrossedChildMiddle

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

||| First deletion, installed window including both boundaries. Only the two
||| sibling retirements are kept. Their physical order comes from each own
||| indexed native source and survivor, not from a fixed action map.
public export
0 l3r10CrossedChildMiddle : (order : Bool) ->
  L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) 1 [MkRegistrationGeneration 3 8])
    (nextOrdinal (l3r10CrossedChildPrefix order)) (nextLive (l3r10CrossedChildPrefix order)) 9 2
    (drop 7 (l3r7FixtureWord order)) (drop 7 (l3r9CrossedReplayWord False order))
    (sourceTail (l3r10CrossedChildPrefix order)) (survivorTail (l3r10CrossedChildPrefix order))
l3r10CrossedChildMiddle order = chosen order
  where
    mask : (side : Bool) -> L3R10SegmentMask (take 9 (drop 7 (l3r7FixtureWord side)))
      (take 2 (drop 7 (l3r9CrossedReplayWord False side)))
    mask False = L3R10Drop (LBegin 1) $ L3R10Drop (OInsert 3 (ChildOf 1) (l3r7FixtureComponent 3)) $
      L3R10Drop (LAdvance 1) $ L3R10Drop (LAdvance 1) $ L3R10Drop (ORetire 3) $
      L3R10Keep (ORetire 1) $ L3R10Keep (ORetire 2) $
      L3R10Drop (LLeave 1) $ L3R10Drop (LUnload 1) L3R10MaskEnd
    mask True = L3R10Drop (LBegin 1) $ L3R10Drop (OInsert 3 (ChildOf 1) (l3r7FixtureComponent 3)) $
      L3R10Drop (LAdvance 1) $ L3R10Drop (LAdvance 1) $ L3R10Drop (ORetire 3) $
      L3R10Keep (ORetire 2) $ L3R10Keep (ORetire 1) $
      L3R10Drop (LLeave 1) $ L3R10Drop (LUnload 1) L3R10MaskEnd

    0 observe : (side : Bool) -> Maybe (L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 1 [MkRegistrationGeneration 3 8])
      (nextOrdinal (l3r10CrossedChildPrefix side)) (nextLive (l3r10CrossedChildPrefix side)) 9 2
      (drop 7 (l3r7FixtureWord side)) (drop 7 (l3r9CrossedReplayWord False side))
      (sourceTail (l3r10CrossedChildPrefix side)) (survivorTail (l3r10CrossedChildPrefix side)))
    observe side = l3r10CheckSegmentPair
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {sourceFirst = sourceCut (l3r10CrossedChildPrefix side)} {survivorFirst = survivorCut (l3r10CrossedChildPrefix side)}
      {sourceEnd = DPair.fst (l3r7FixtureReach side)} {survivorEnd = DPair.fst (l3r9CrossedProjectedReplay False side)}
      {sourceOps = drop 7 (l3r7FixtureWord side)} {survivorOps = drop 7 (l3r9CrossedReplayWord False side)}
      {source = sourceTail (l3r10CrossedChildPrefix side)} {survivor = survivorTail (l3r10CrossedChildPrefix side)}
      (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 1 [MkRegistrationGeneration 3 8])
      (l3r10DecideEpisodeRole (the (DecEq Nat) %search) 1 [MkRegistrationGeneration 3 8])
      (nextOrdinal (l3r10CrossedChildPrefix side)) (nextLive (l3r10CrossedChildPrefix side)) 9 2 (mask side)
      (sourceRemainderWord (l3r10CrossedChildPrefix side)) (survivorRemainderWord (l3r10CrossedChildPrefix side))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) -> L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (EpisodeGenerationDeletedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 1 [MkRegistrationGeneration 3 8])
      (nextOrdinal (l3r10CrossedChildPrefix side)) (nextLive (l3r10CrossedChildPrefix side)) 9 2
      (drop 7 (l3r7FixtureWord side)) (drop 7 (l3r9CrossedReplayWord False side))
      (sourceTail (l3r10CrossedChildPrefix side)) (survivorTail (l3r10CrossedChildPrefix side))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
