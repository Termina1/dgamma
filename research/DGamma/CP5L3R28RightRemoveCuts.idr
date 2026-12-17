module DGamma.CP5L3R28RightRemoveCuts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R28ReadOwnSuffix
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The suffix beginning at physical cut 19 of the actual right run.
||| Its two checked heads give cut 20 and the final cut 21.
public export
0 l3r28RightRemoveCuts :
  (cut : SystemState Nat Void (const Unit) Unit Void **
    prior : Transitions (MkSystemState () emptyContext) cut **
    tail : Transitions cut (DPair.fst l3r28RightReach) **
    ( L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r7FixtureWord True) prior,
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) [ORemove 3, ORemove 1] tail,
      appendTransitions prior tail = DPair.fst (DPair.snd l3r28RightReach)))
l3r28RightRemoveCuts = l3r28ReadOwnSuffix (l3r7FixtureWord True) {suffix = [ORemove 3, ORemove 1]}
  (DPair.snd (DPair.snd l3r28RightReach))
