module DGamma.CP5L3R9CrossedProjectedReplay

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
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native re-execution of each proposed subsequence, from the original
||| empty initial state. This proves legality of all reached native edges,
||| not that the canonical deletion producer selects this subsequence.
public export
0 l3r9CrossedProjectedReplay : (afterRoot : Bool) -> (order : Bool) ->
  (end : SystemState Nat Void (const Unit) Unit Void **
    tape : Transitions (MkSystemState () emptyContext) end **
    L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r9CrossedReplayWord afterRoot order) tape)
l3r9CrossedProjectedReplay afterRoot order = side afterRoot order
  where
    0 obtain : {a : Type} -> (observed : Maybe a) -> (0 success : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    0 replay : (endRoot : Bool) -> (selected : Bool) ->
      Maybe (end : SystemState Nat Void (const Unit) Unit Void **
        tape : Transitions (MkSystemState () emptyContext) end **
        L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r9CrossedReplayWord endRoot selected) tape)
    replay endRoot selected = l3r7ExecuteWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (MkSystemState () emptyContext) (l3r9CrossedReplayWord endRoot selected)

    0 side : (endRoot : Bool) -> (selected : Bool) ->
      (end : SystemState Nat Void (const Unit) Unit Void **
        tape : Transitions (MkSystemState () emptyContext) end **
        L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r9CrossedReplayWord endRoot selected) tape)
    side False False = obtain (replay False False) Refl
    side False True = obtain (replay False True) Refl
    side True False = obtain (replay True False) Refl
    side True True = obtain (replay True True) Refl
