module DGamma.CP5L3R10CrossedRootWindow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10CloseCheckedTail
import DGamma.CP5L3R10InstalledWord
import DGamma.CP5L3R10ClosedWindowAt
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root 0 closes on the same native intermediate tape used as the survivor
||| of the actor 1 segments. Its Begin is at 1 and its Unload is at 11 in
||| this intermediate coordinate system (original sites 1 and 18).
export
0 l3r10CrossedRootWindow : (order : Bool) ->
  (window : LocatedClosedEpisode Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) 0
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False order))) **
    (transitionCount (traceBeforeOpening window) = 1,
      transitionCount (closedInside (locatedEpisode window)) = 9))
l3r10CrossedRootWindow order = chosen order
  where
    0 observe : (side : Bool) ->
      Maybe (window : LocatedClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 0
        (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))) **
        (transitionCount (traceBeforeOpening window) = 1,
          transitionCount (closedInside (locatedEpisode window)) = 9))
    observe side = l3r10ClosedWindowAt
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {first = MkSystemState () emptyContext} {end = DPair.fst (l3r9CrossedProjectedReplay False side)}
      {word = l3r9CrossedReplayWord False side} {tape = DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))}
      0 1 9 (DPair.snd (DPair.snd (l3r9CrossedProjectedReplay False side)))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) ->
      (window : LocatedClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 0
        (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay False side))) **
        (transitionCount (traceBeforeOpening window) = 1,
          transitionCount (closedInside (locatedEpisode window)) = 9))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
