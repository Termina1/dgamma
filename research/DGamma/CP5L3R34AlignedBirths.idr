module DGamma.CP5L3R34AlignedBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R21BirthYield
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21RootZeroAnchor
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthYield
import DGamma.CP5L3R34RightCursor
import DGamma.CP5L3R34RightNativeBirth
import DGamma.CP5L3R34RightRootAnchor
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Match slot zero, tag two and the same earlier external Root0 input in
||| both directions, on the two particular native birth packets.
public export
0 l3r34AlignedBirths :
  ( L3R17AlignedBirth (L3R17BornGenerated (l3r21NativeBirth True)) (L3R17BornGenerated l3r34RightNativeBirth),
    L3R17AlignedBirth (L3R17BornGenerated l3r34RightNativeBirth) (L3R17BornGenerated (l3r21NativeBirth True)) )
l3r34AlignedBirths =
  ( L3R17AlignGenerated (l3r21NativeBirth True) l3r34RightNativeBirth
      Refl Refl (L3R17AlignExternal (l3r21RootZeroAnchor True) l3r34RightRootAnchor),
    L3R17AlignGenerated l3r34RightNativeBirth (l3r21NativeBirth True)
      Refl Refl (L3R17AlignExternal l3r34RightRootAnchor (l3r21RootZeroAnchor True)) )
