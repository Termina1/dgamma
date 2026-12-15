module DGamma.CP5L3R33EndReadback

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

||| Observe both actual final registries: healthy/quiet, common active
||| Root0, and a present child whose retire/phase/support observations differ.
public export
0 l3r33EndReadback :
  ( registryWellFormed {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst (l3r21RetainedReach True)) = True,
    registryWellFormed {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (afterRetire l3r33ActualFork) = True,
    quiet {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst (l3r21RetainedReach True)) = True,
    quiet {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (afterRetire l3r33ActualFork) = True,
    noFailedFibers {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} (DPair.fst (l3r21RetainedReach True)) = True,
    noFailedFibers {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} (afterRetire l3r33ActualFork) = True,
    map (\row => isActive (fiberLifecycle row)) (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r21RetainedReach True)))) = Just True,
    map (\row => isActive (fiberLifecycle row)) (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 0 (registry (afterRetire l3r33ActualFork))) = Just True,
    map (\row => (fiberParent row, retired row, isActive (fiberLifecycle row)))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 2 (registry (DPair.fst (l3r21RetainedReach True)))) = Just (ChildOf 0, False, True),
    map (\row => (fiberParent row, retired row, isInactive (fiberLifecycle row)))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 2 (registry (afterRetire l3r33ActualFork))) = Just (ChildOf 0, True, True),
    isSupported {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} 2 (DPair.fst (l3r21RetainedReach True)) = True,
    isSupported {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} 2 (afterRetire l3r33ActualFork) = False )
l3r33EndReadback = MkPair Refl (MkPair Refl (MkPair Refl (MkPair Refl (MkPair Refl (MkPair Refl
  (MkPair Refl (MkPair Refl (MkPair Refl (MkPair Refl (MkPair Refl Refl))))))))))
