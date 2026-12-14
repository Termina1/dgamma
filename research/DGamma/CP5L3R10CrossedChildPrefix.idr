module DGamma.CP5L3R10CrossedChildPrefix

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

||| First deletion, pre-Begin segment: sites 0..6 are kept on both native
||| tapes. It checks them against the exact grandchild-generation predicate,
||| not against equality of the projected words alone.
public export
0 l3r10CrossedChildPrefix : (order : Bool) ->
  L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8]) Z [] 7 7
    (l3r7FixtureWord order) (l3r9CrossedReplayWord False order)
    (DPair.fst (DPair.snd (l3r7FixtureReach order))) (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False order)))
l3r10CrossedChildPrefix order = chosen order
  where
    mask : (side : Bool) -> L3R10SegmentMask (take 7 (l3r7FixtureWord side))
      (take 7 (l3r9CrossedReplayWord False side))
    mask False = L3R10Keep (OInsert 0 Root (l3r7FixtureComponent 0)) $
      L3R10Keep (LBegin 0) $ L3R10Keep (OInsert 1 (ChildOf 0) (l3r7FixtureComponent 1)) $
      L3R10Keep (LAdvance 0) $ L3R10Keep (OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2)) $
      L3R10Keep (LAdvance 0) $ L3R10Keep (LAdvance 0) L3R10MaskEnd
    mask True = L3R10Keep (OInsert 0 Root (l3r7FixtureComponent 0)) $
      L3R10Keep (LBegin 0) $ L3R10Keep (OInsert 1 (ChildOf 0) (l3r7FixtureComponent 1)) $
      L3R10Keep (LAdvance 0) $ L3R10Keep (OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2)) $
      L3R10Keep (LAdvance 0) $ L3R10Keep (LAdvance 0) L3R10MaskEnd

    0 observe : (side : Bool) -> Maybe (L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8]) Z [] 7 7
      (l3r7FixtureWord side) (l3r9CrossedReplayWord False side)
      (DPair.fst (DPair.snd (l3r7FixtureReach side))) (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))))
    observe side = l3r10CheckSegmentPair
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {sourceFirst = MkSystemState () emptyContext} {survivorFirst = MkSystemState () emptyContext}
      {sourceEnd = DPair.fst (l3r7FixtureReach side)} {survivorEnd = DPair.fst (l3r9CrossedProjectedReplay False side)}
      {sourceOps = l3r7FixtureWord side} {survivorOps = l3r9CrossedReplayWord False side}
      {source = DPair.fst (DPair.snd (l3r7FixtureReach side))}
      {survivor = DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))}
      (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8])
      (decGenerationOwnedActor (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8])
      Z [] 7 7 (mask side)
      (DPair.snd (DPair.snd (l3r7FixtureReach side))) (DPair.snd (DPair.snd (l3r9CrossedProjectedReplay False side)))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) ->
      L3R10CheckedSegmentPair (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (GenerationOwnedActor {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
          (the (DecEq Nat) %search) [MkRegistrationGeneration 3 8]) Z [] 7 7
        (l3r7FixtureWord side) (l3r9CrossedReplayWord False side)
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side)))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
