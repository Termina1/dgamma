module DGamma.R249R189SourceReadKind

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R249OpenRequest
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the successful native reads of the original six-edge tape.
public export
0 r249R189SourceReadKind :
  (ordinal : Nat) -> (action : Action Nat R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) = Just action ->
  Either (R249OpenRequest action)
    (Either (action = OInsert 0 Root r45Child) (action = OInsert 1 Root r45Child))
r249R189SourceReadKind Z action read = Right (Left (sym (justInjective read)))
r249R189SourceReadKind (S Z) action read = Right (Right (sym (justInjective read)))
r249R189SourceReadKind (S (S Z)) action read = Left (replace {p = R249OpenRequest} (justInjective read) (R249OpenBegin 0))
r249R189SourceReadKind (S (S (S Z))) action read = Left (replace {p = R249OpenRequest} (justInjective read) (R249OpenAdvance 0))
r249R189SourceReadKind (S (S (S (S Z)))) action read = Left (replace {p = R249OpenRequest} (justInjective read) (R249OpenBegin 1))
r249R189SourceReadKind (S (S (S (S (S Z))))) action read = Left (replace {p = R249OpenRequest} (justInjective read) (R249OpenAdvance 1))
r249R189SourceReadKind (S (S (S (S (S (S more)))))) action read = case read of Refl impossible
