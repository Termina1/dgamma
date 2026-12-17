module DGamma.CP5L3R17CrossedChildOneAligned

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15ChildOneYield
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17CrossedExternalRoot
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pair the actual 1@2 births through their live parent 0@0: first external
||| input on both tapes. This does not read the CP3/A9 image of either birth.
public export
0 l3r17CrossedChildOneAligned : (sideL, sideR : Bool) ->
  L3R17AlignedBirth (L3R17BornGenerated (l3r17ChildOneBirth sideL))
    (L3R17BornGenerated (l3r17ChildOneBirth sideR))
l3r17CrossedChildOneAligned sideL sideR =
  L3R17AlignGenerated (l3r17ChildOneBirth sideL) (l3r17ChildOneBirth sideR) Refl Refl
    (L3R17AlignExternal (l3r17CrossedExternalRoot sideL) (l3r17CrossedExternalRoot sideR))
