module DGamma.CP5L3R10CrossedChildWindow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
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

||| First selected native window: actor 1 opens at 7 and closes at 15 on
||| each original L3R7 tape. The seven interior edges include the two distinct
||| native orderings of the sibling retirements.
export
0 l3r10CrossedChildWindow : (order : Bool) ->
  (window : LocatedClosedEpisode Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) 1
    (DPair.fst (DPair.snd (l3r7FixtureReach order))) **
    (transitionCount (traceBeforeOpening window) = 7,
      transitionCount (closedInside (locatedEpisode window)) = 7))
l3r10CrossedChildWindow order = chosen order
  where
    0 observe : (side : Bool) ->
      Maybe (window : LocatedClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 1
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        (transitionCount (traceBeforeOpening window) = 7,
          transitionCount (closedInside (locatedEpisode window)) = 7))
    observe side = l3r10ClosedWindowAt
      {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
      {first = MkSystemState () emptyContext} {end = DPair.fst (l3r7FixtureReach side)}
      {word = l3r7FixtureWord side} {tape = DPair.fst (DPair.snd (l3r7FixtureReach side))}
      1 7 7 (DPair.snd (DPair.snd (l3r7FixtureReach side)))

    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 exact : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 chosen : (side : Bool) ->
      (window : LocatedClosedEpisode Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) 1
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        (transitionCount (traceBeforeOpening window) = 7,
          transitionCount (closedInside (locatedEpisode window)) = 7))
    chosen False = obtain (observe False) Refl
    chosen True = obtain (observe True) Refl
