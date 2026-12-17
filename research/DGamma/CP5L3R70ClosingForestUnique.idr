module DGamma.CP5L3R70ClosingForestUnique

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory

%default total
%unbound_implicits off

0 forestBirthOrdinal : Nat -> Maybe Nat
forestBirthOrdinal Z = Just 0
forestBirthOrdinal (S Z) = Just 1
forestBirthOrdinal (S (S Z)) = Just 3
forestBirthOrdinal (S (S (S Z))) = Just 6
forestBirthOrdinal (S (S (S (S _)))) = Nothing

0 forestBirthSiteLaw : Nat -> ForestAction -> Type
forestBirthSiteLaw site (OInsert n _ _) = forestBirthOrdinal n = Just site
forestBirthSiteLaw _ _ = Unit

0 forestBirthSites : (side : Bool) -> L3R10WordSiteLaws forestBirthSiteLaw 0 (forestWord side)
forestBirthSites side =
  L3R10WordLawsNext Refl $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd

export
0 forestUnique : (side : Bool) ->
  UniqueRawNameInsertions Nat Void Unit Void (const Unit) forestNames forestKeys (forestTrace side)
forestUnique side = MkUniqueRawNameInsertions
  (\n, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    justInjective (trans (sym (atBirth n leftParent leftComponent left)) (atBirth n rightParent rightComponent right)))
  where
    0 atBirth : (n : Nat) -> (parent : Parent Nat) -> (component : ForestComponent) ->
      (birth : LocatedActionOccurrence (OInsert n parent component) (forestTrace side)) ->
      forestBirthOrdinal n = Just (locatedActionOrdinal birth)
    atBirth n parent component birth = l3r10ConsumeSiteLaw {start = 0}
      (l3r10CheckedWordSite (forestLabels side) (locatedActionOrdinal birth) (OInsert n parent component)
        (rawClosingActionAtLocated Nat Void Unit Void (const Unit) (forestTrace side) (OInsert n parent component) birth))
      (forestBirthSites side)
