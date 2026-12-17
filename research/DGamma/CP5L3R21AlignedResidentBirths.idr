module DGamma.CP5L3R21AlignedResidentBirths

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
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native ancestry alignment pairs different child names and birth cuts.
||| The common parent comes from the actual externally anchored root births.
public export
0 l3r21AlignedResidentBirths :
  L3R17AlignedBirth (L3R17BornGenerated (l3r21NativeBirth False))
    (L3R17BornGenerated (l3r21NativeBirth True))
l3r21AlignedResidentBirths = L3R17AlignGenerated (l3r21NativeBirth False) (l3r21NativeBirth True)
  Refl Refl (L3R17AlignExternal (l3r21RootZeroAnchor False) (l3r21RootZeroAnchor True))
