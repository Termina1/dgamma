module DGamma.CP5L3R33LeftBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R21LocatedBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R7FixtureKey
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the original R21 True occurrence, with its native ordinal unchanged.
public export
0 l3r33LeftBirth : (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit)
  (DPair.fst (DPair.snd (l3r21RetainedReach True))) 2 (MkRegistrationGeneration 2 5) **
    birthComponent birth = l3r7FixtureComponent 3)
l3r33LeftBirth = case l3r21LocatedBirth True of
  (occurred ** (site, _)) => (MkL3R32LocatedGeneratedBirth 0 (l3r7FixtureComponent 3) occurred
    (cong (MkRegistrationGeneration 2) (sym site)) ** Refl)
