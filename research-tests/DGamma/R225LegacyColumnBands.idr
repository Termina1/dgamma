module DGamma.R225LegacyColumnBands

import DGamma.Metatheory
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedWholeSpike
import Data.List
import Data.Nat

%default total
%unbound_implicits off

||| A row only rotates its own interval.
export
0 legacyRowBefore : (start, width, ordinal : Nat) -> LT ordinal start ->
  o19RowPull start width ordinal = ordinal
legacyRowBefore Z width ordinal fits = void (uninhabited fits)
legacyRowBefore (S start) width Z fits = Refl
legacyRowBefore (S start) width (S ordinal) (LTESucc fits) =
  cong S (legacyRowBefore start width ordinal fits)
