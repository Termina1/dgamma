module DGamma.CP5L3R10CrossedRootPrefix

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
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root deletion on the exact native intermediate, before its Begin:
||| keep the root birth at site 0 on both the intermediate and terminal tapes.
public export
0 l3r10CrossedRootPrefix : (order : Bool) ->
  L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]) Z [] 1 1
    (l3r9CrossedReplayWord False order) (l3r9CrossedReplayWord True order)
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False order))) (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True order)))
l3r10CrossedRootPrefix order = chosen order
  where
    mask : (side : Bool) -> L3R10SegmentMask (take 1 (l3r9CrossedReplayWord False side))
      (take 1 (l3r9CrossedReplayWord True side))
    mask False = L3R10Keep (OInsert 0 Root (l3r7FixtureComponent 0)) L3R10MaskEnd
    mask True = L3R10Keep (OInsert 0 Root (l3r7FixtureComponent 0)) L3R10MaskEnd

    0 observe : (side : Bool) -> Maybe (L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]) Z [] 1 1
      (l3r9CrossedReplayWord False side) (l3r9CrossedReplayWord True side)
      (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))) (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))))
    observe side = l3r10CheckSegmentPair
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {sourceFirst = MkSystemState () emptyContext} {survivorFirst = MkSystemState () emptyContext}
      {sourceEnd = DPair.fst (l3r9CrossedProjectedReplay False side)} {survivorEnd = DPair.fst (l3r9CrossedProjectedReplay True side)}
      {sourceOps = l3r9CrossedReplayWord False side} {survivorOps = l3r9CrossedReplayWord True side}
      {source = DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))}
      {survivor = DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))}
      (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      (decGenerationOwnedActor (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      Z [] 1 1 (mask side)
      (DPair.snd (DPair.snd (l3r9CrossedProjectedReplay False side))) (DPair.snd (DPair.snd (l3r9CrossedProjectedReplay True side)))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) ->
      L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
          (the (DecEq Nat) %search) [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]) Z [] 1 1
        (l3r9CrossedReplayWord False side) (l3r9CrossedReplayWord True side)
        (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))) (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
