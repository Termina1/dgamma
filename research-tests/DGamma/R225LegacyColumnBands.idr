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

||| Later columns begin strictly later, so none can change a prefix slot.
export
0 legacyColumnsBefore : (start, width, height, ordinal : Nat) -> LT ordinal start ->
  o19SitesPull (o19ColumnSites start width height) ordinal = ordinal
legacyColumnsBefore start width Z ordinal fits = Refl
legacyColumnsBefore start width (S height) ordinal fits =
  trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) ordinal)
    (trans (cong (o19SitesPull (o19RowSites start width))
      (legacyColumnsBefore (S start) width height ordinal (lteSuccRight fits)))
      (trans (o19RowSitesPull start width ordinal) (legacyRowBefore start width ordinal fits)))
