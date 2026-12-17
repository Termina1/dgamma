module DGamma.CP5L3R17CrossedChildThreeAligned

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
import DGamma.CP5L3R15ChildThreeYield
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildThreeBirth
import DGamma.CP5L3R17CrossedChildOneAligned
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual grandchild alignment descends 3@8 -> 1@2 -> external 0@0
||| on both originals. Its slot zero is local to the Child1 program.
public export
0 l3r17CrossedChildThreeAligned : (sideL, sideR : Bool) ->
  L3R17AlignedBirth (L3R17BornGenerated (l3r17ChildThreeBirth sideL))
    (L3R17BornGenerated (l3r17ChildThreeBirth sideR))
l3r17CrossedChildThreeAligned sideL sideR =
  L3R17AlignGenerated (l3r17ChildThreeBirth sideL) (l3r17ChildThreeBirth sideR) Refl Refl
    (l3r17CrossedChildOneAligned sideL sideR)
