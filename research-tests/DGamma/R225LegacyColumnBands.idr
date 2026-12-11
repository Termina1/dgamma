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

||| The left block moves right once per column; the reverse pull through
||| the tail lands inside the first row, not on its moved right opening.
export
0 legacyColumnsLeft : (start, width, height, offset : Nat) -> LT offset width ->
  o19SitesPull (o19ColumnSites start width height) ((start + height) + offset) = start + offset
legacyColumnsLeft start width Z offset fits = cong (+ offset) (plusZeroRightNeutral start)
legacyColumnsLeft start width (S height) offset fits =
  trans (cong (o19SitesPull (o19ColumnSites start width (S height)))
    (cong (+ offset) (sym (plusSuccRightSucc start height))))
    (trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height)
      (((S start) + height) + offset))
      (trans (cong (o19SitesPull (o19RowSites start width))
        (trans (legacyColumnsLeft (S start) width height offset fits) (plusSuccRightSucc start offset)))
        (trans (o19RowSitesPull start width (start + S offset)) (o19RowPullInside start width offset fits))))
