module DGamma.CP5L3R21LocatedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LocateCursorHead
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native locations used by later coverage: the actual checked Insert,
||| its physical ordinal, and the same source used by the catalog proof.
public export
0 l3r21LocatedBirth : (side : Bool) ->
  (located : LocatedActionOccurrence
    (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3))
    (cutTape (l3r21RetainedCursor side)) **
    (locatedActionOrdinal located = (if side then 5 else 3),
     actionBeforeState located = cutState (DPair.fst (DPair.snd (l3r21BirthCut side)))))
l3r21LocatedBirth side = l3r17LocateCursorHead (DPair.fst (DPair.snd (l3r21BirthCut side)))
  (DPair.snd (DPair.snd (l3r21BirthCut side)))
