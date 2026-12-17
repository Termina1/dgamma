module DGamma.R249R189SourceNoUnload

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native Unload is absent everywhere on the actual original tape.
public export
0 r249R189SourceNoUnload :
  (ordinal, actor : Nat) -> rawClosingActionAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) = Just (LUnload actor) -> Void
r249R189SourceNoUnload Z actor read = case read of Refl impossible
r249R189SourceNoUnload (S Z) actor read = case read of Refl impossible
r249R189SourceNoUnload (S (S Z)) actor read = case read of Refl impossible
r249R189SourceNoUnload (S (S (S Z))) actor read = case read of Refl impossible
r249R189SourceNoUnload (S (S (S (S Z)))) actor read = case read of Refl impossible
r249R189SourceNoUnload (S (S (S (S (S Z))))) actor read = case read of Refl impossible
r249R189SourceNoUnload (S (S (S (S (S (S more)))))) actor read = case read of Refl impossible
