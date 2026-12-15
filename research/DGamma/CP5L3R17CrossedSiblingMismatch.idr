module DGamma.CP5L3R17CrossedSiblingMismatch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17AlignedGeneratedSlotTag
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17ChildTwoBirth
import DGamma.CP5L3R17GeneratedBirth
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the original tapes, 1@2 and 2@4 share the root generation but not
||| the native slot (0 versus 1) or the real pending yield tag (0 versus 1).
public export
0 l3r17CrossedSiblingMismatch : (sideL, sideR : Bool) ->
  ( Not (L3R17AlignedBirth (L3R17BornGenerated (l3r17ChildOneBirth sideL))
      (L3R17BornGenerated (l3r17ChildTwoBirth sideR))),
    Not (yieldTag (birthYield (l3r17ChildOneBirth sideL)) =
      yieldTag (birthYield (l3r17ChildTwoBirth sideR))))
l3r17CrossedSiblingMismatch sideL sideR =
  ( \paired => distinct (fst (l3r17AlignedGeneratedSlotTag paired)),
    \sameTag => distinct (trans (sym (nativeYieldTag (l3r17ChildOneBirth sideL)))
      (trans sameTag (nativeYieldTag (l3r17ChildTwoBirth sideR)))))
  where
    0 distinct : Z = S Z -> Void
    distinct Refl impossible
