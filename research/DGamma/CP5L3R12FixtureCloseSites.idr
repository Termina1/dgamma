module DGamma.CP5L3R12FixtureCloseSites

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R12ObservedWordSite
import Data.List

%default total
%unbound_implicits off

||| Suffix-relative coordinates: 3+15 = 18, 5+13 = 18, 9+6 = 15.
||| The only case split is the order of the two raw retirement actions.
public export
0 l3r12FixtureCloseSites : (side : Bool) ->
  (L3R10WordSite 15 (drop 3 (l3r7FixtureWord side)) (LUnload 0),
   L3R10WordSite 13 (drop 5 (l3r7FixtureWord side)) (LUnload 0),
   L3R10WordSite 6 (drop 9 (l3r7FixtureWord side)) (LUnload 1))
l3r12FixtureCloseSites False =
  ( l3r12ObservedWordSite 15 (drop 3 (l3r7FixtureWord False)) Refl,
    l3r12ObservedWordSite 13 (drop 5 (l3r7FixtureWord False)) Refl,
    l3r12ObservedWordSite 6 (drop 9 (l3r7FixtureWord False)) Refl)
l3r12FixtureCloseSites True =
  ( l3r12ObservedWordSite 15 (drop 3 (l3r7FixtureWord True)) Refl,
    l3r12ObservedWordSite 13 (drop 5 (l3r7FixtureWord True)) Refl,
    l3r12ObservedWordSite 6 (drop 9 (l3r7FixtureWord True)) Refl)
