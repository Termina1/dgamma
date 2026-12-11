module DGamma.R228R189LegacyTwin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R224LegacySyntax
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The original source root occurrence classifier for the real six-edge trace.
public export
0 restoredBirthPosition : (selected, ordinal : Nat) ->
  (rawInsertionNameAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) =
    Just selected) -> (ordinal = selected)
restoredBirthPosition selected Z observed = justInjective observed
restoredBirthPosition selected (S Z) observed = justInjective observed
restoredBirthPosition selected (S (S Z)) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S Z))) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S (S Z)))) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S (S (S Z))))) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S (S (S (S later)))))) observed =
  case observed of Refl impossible

||| The original raw-name uniqueness, determined at authentic insertion positions.
public export
0 restoredIndependentUnique : UniqueRawNameInsertions Nat R45Key Unit String R45Value
  r45NameEq r45KeyEq (restoredIndependentTrace False)
restoredIndependentUnique = MkUniqueRawNameInsertions
  (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (restoredBirthPosition selected (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
        selected leftParent leftComponent left))
      (sym (restoredBirthPosition selected (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
          selected rightParent rightComponent right))))
