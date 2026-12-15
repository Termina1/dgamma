module DGamma.CP5L3R30RightRemoveOccurrence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R28RightRemoveCuts
import DGamma.CP5L3R30CheckedCount
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Locate the first checked suffix edge on the original R28 right tape.
||| Keep its checked prefix available for the empty-origin stamp scan.
public export
0 l3r30RightRemoveOccurrence :
  (removed : LocatedActionOccurrence (ORemove 3) (DPair.fst (DPair.snd l3r28RightReach)) **
    ( locatedActionOrdinal removed = 19,
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (l3r7FixtureWord True) (beforeActionOccurrence removed)))
l3r30RightRemoveOccurrence = case l3r28RightRemoveCuts of
  (cut ** prior ** _ ** (prefixWord, suffixWord, joined)) =>
    case l3r12UnconsCheckedWord suffixWord of
      L3R12Uncons {middle} removed tail exact _ =>
        (MkLocatedActionOccurrence cut middle prior removed tail exact joined **
          (l3r30CheckedCount prefixWord, prefixWord))
