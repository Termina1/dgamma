module DGamma.CP5L3R12FixtureInsertionLaws

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R12FixtureBirthOrdinal
import DGamma.CP5L3R12FixtureInsertionSiteLaw
import Data.List

%default total
%unbound_implicits off

||| Exhaust every raw position of both words, including the root Insert.
||| The shared prefix is symbolic in the crossed retirement order.
public export
0 l3r12FixtureInsertionLaws : (side : Bool) ->
  L3R10WordSiteLaws L3R12FixtureInsertionSiteLaw 0 (l3r7FixtureWord side)
l3r12FixtureInsertionLaws side =
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ rest side
  where
    0 rest : (order : Bool) -> L3R10WordSiteLaws L3R12FixtureInsertionSiteLaw 12 (drop 12 (l3r7FixtureWord order))
    rest False =
      L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
      L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd
    rest True =
      L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
      L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd
