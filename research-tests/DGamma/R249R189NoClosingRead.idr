module DGamma.R249R189NoClosingRead

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| No coordinate of the **original** R189 tape reads a Retire or Remove.
public export
0 r249R189NoClosingRead :
  (ordinal, actor : Nat) -> (removal : Bool) ->
  rawClosingActionAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) =
    Just (generatedOrchestrationAction Nat R45Key Unit String R45Value removal actor) -> Void
r249R189NoClosingRead Z actor False read = case read of Refl impossible
r249R189NoClosingRead Z actor True read = case read of Refl impossible
r249R189NoClosingRead (S Z) actor False read = case read of Refl impossible
r249R189NoClosingRead (S Z) actor True read = case read of Refl impossible
r249R189NoClosingRead (S (S Z)) actor False read = case read of Refl impossible
r249R189NoClosingRead (S (S Z)) actor True read = case read of Refl impossible
r249R189NoClosingRead (S (S (S Z))) actor False read = case read of Refl impossible
r249R189NoClosingRead (S (S (S Z))) actor True read = case read of Refl impossible
r249R189NoClosingRead (S (S (S (S Z)))) actor False read = case read of Refl impossible
r249R189NoClosingRead (S (S (S (S Z)))) actor True read = case read of Refl impossible
r249R189NoClosingRead (S (S (S (S (S Z))))) actor False read = case read of Refl impossible
r249R189NoClosingRead (S (S (S (S (S Z))))) actor True read = case read of Refl impossible
r249R189NoClosingRead (S (S (S (S (S (S farther)))))) actor False read = case read of Refl impossible
r249R189NoClosingRead (S (S (S (S (S (S farther)))))) actor True read = case read of Refl impossible
