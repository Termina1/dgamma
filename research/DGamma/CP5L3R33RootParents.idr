module DGamma.CP5L3R33RootParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LocateCursorHead
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21ResidentOwnOpening
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33AppendChecked
import DGamma.CP5L3R33ReadCheckedPrefix
import DGamma.CP5L3R33RetireBeforeBegin
import DGamma.CP5L3R33RetiredFork
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The two other live generations are external roots, not birth demands.
public export
0 l3r33RootParents :
  (map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r21RetainedReach True)))) = Just Root,
   map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 4 (registry (DPair.fst (l3r21RetainedReach True)))) = Just Root,
   map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry (afterRetire l3r33ActualFork))) = Just Root,
   map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 4 (registry (afterRetire l3r33ActualFork))) = Just Root)
l3r33RootParents = (Refl, Refl, Refl, Refl)
