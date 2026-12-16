module DGamma.CP5L3R33SharedPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21ResidentOwnOpening
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33AppendChecked
import DGamma.CP5L3R33ReadCheckedPrefix
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the existing child's own opening cut; do not reconstruct the common tape.
public export
0 l3r33SharedPrefix :
  (word : List (Action Nat Void (const Unit) Unit Void) **
    nativePrefix : Transitions (MkSystemState () emptyContext)
      (cutState (DPair.fst (DPair.snd (l3r21ResidentOwnOpening True)))) **
    (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) word nativePrefix,
      appendTransitions nativePrefix (cutTape (DPair.fst (DPair.snd (l3r21ResidentOwnOpening True)))) =
        DPair.fst (DPair.snd (l3r21RetainedReach True))))
l3r33SharedPrefix = l3r33ReadCheckedPrefix (fst (DPair.snd (DPair.snd (l3r21ResidentOwnOpening True))))
