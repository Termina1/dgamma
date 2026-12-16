module DGamma.CP5L3R33RetiredFork

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Existential fork at the reached cut. The left tail and the new checked
||| retirement are joined to exactly the same native prefix.
public export
record L3R33RetiredFork
  {leftEnd : SystemState Nat Void (const Unit) Unit Void}
  (left : Transitions (MkSystemState () emptyContext) leftEnd) where
  constructor MkL3R33RetiredFork
  atFork : SystemState Nat Void (const Unit) Unit Void
  prefixActions : List (Action Nat Void (const Unit) Unit Void)
  forkPrefix : Transitions (MkSystemState () emptyContext) atFork
  leftSuffix : Transitions atFork leftEnd
  0 nativePrefix : L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) prefixActions forkPrefix
  0 leftSuffixChecked : L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) [LBegin 2, LAdvance 2] leftSuffix
  0 leftForkExact : appendTransitions forkPrefix leftSuffix = left
  afterRetire : SystemState Nat Void (const Unit) Unit Void
  0 retireChecked : checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (ORetire 2) atFork =
    Just (ORetireTag, afterRetire)
  rightTape : Transitions (MkSystemState () emptyContext) afterRetire
  0 rightForkExact : rightTape = appendTransitions forkPrefix
    (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (ORetire 2) ORetireTag retireChecked) NoTransitions)
  0 rightWordChecked : L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (prefixActions ++ [ORetire 2]) rightTape
