module DGamma.CP5L3R33RightBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R10LocateCheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightChecked
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact native birth of the retired child on the assembled right tape.
public export
0 l3r33RightBirth : (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit)
  (rightTape l3r33ActualFork) 2 (MkRegistrationGeneration 2 5) ** birthComponent birth = l3r7FixtureComponent 3)
l3r33RightBirth = case l3r10LocateCheckedWordSite l3r33RightChecked
  (L3R10WordTail (L3R10WordTail (L3R10WordTail (L3R10WordTail (L3R10WordTail L3R10WordHead))))) of
    (occurred ** site) => (MkL3R32LocatedGeneratedBirth 0 (l3r7FixtureComponent 3) occurred (cong (MkRegistrationGeneration 2) (sym site)) ** Refl)
