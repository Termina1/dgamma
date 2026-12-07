module DGamma.CP5O19UntouchedAttachedSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19AttachedReachSpike
import DGamma.CP5O19OneSidedRootRowSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.Maybe
import DGamma.CP5O19UntouchedCoreSpike

import DGamma.CP5O19ArbitraryAttachedOrderSpike

%default total
%unbound_implicits off

||| Native columns fix all absolute positions ahead of their first site.
export
0 o19ColumnPullStrictPrefix : (start, width, height, ordinal : Nat) -> LT ordinal start ->
  o19SitesPull (o19ColumnSites start width height) ordinal = ordinal
o19ColumnPullStrictPrefix start width Z ordinal bound = Refl
o19ColumnPullStrictPrefix start width (S height) ordinal bound =
  trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) ordinal)
    (trans (cong (o19SitesPull (o19RowSites start width)) (o19ColumnPullStrictPrefix (S start) width height ordinal (lteSuccRight bound)))
      (trans (o19RowSitesPull start width ordinal) (rowBefore start width ordinal bound)))
  where
    0 rowBefore : (point, w, index : Nat) -> LT index point -> o19RowPull point w index = index
    rowBefore Z w index bound = void (uninhabited bound)
    rowBefore (S point) w Z bound = Refl
    rowBefore (S point) w (S index) (LTESucc bound) = cong S (rowBefore point w index bound)

||| Native columns fix the suffix outside BOTH selected complete ranges.
export
0 o19ColumnPullAfterBand : (start, width, height, ordinal : Nat) -> LTE ((start + width) + height) ordinal ->
  o19SitesPull (o19ColumnSites start width height) ordinal = ordinal
o19ColumnPullAfterBand start width Z ordinal bound = Refl
o19ColumnPullAfterBand start width (S height) ordinal bound =
  trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) ordinal)
    (trans (cong (o19SitesPull (o19RowSites start width)) (o19ColumnPullAfterBand (S start) width height ordinal
      (replace {p = \base => LTE base ordinal} (sym (plusSuccRightSucc (start + width) height)) bound)))
      (trans (o19RowSitesPull start width ordinal) (rowBeyond start width ordinal
        (transitive (lteAddRight {m = height} (start + S width)) (replace {p = \base => LTE base ordinal}
          (trans (sym (plusSuccRightSucc (start + width) height)) (cong (+ height) (plusSuccRightSucc start width))) bound)))))
  where
    0 gapOver : (lower, upper : Nat) -> LTE lower upper -> (offset : Nat ** lower + offset = upper)
    gapOver Z upper LTEZero = (upper ** Refl)
    gapOver (S lower) (S upper) (LTESucc enough) = case gapOver lower upper enough of
      (offset ** split) => (offset ** cong S split)
    0 rowBeyond : (point, w, index : Nat) -> LTE (point + S w) index -> o19RowPull point w index = index
    rowBeyond point w index bound = case gapOver (point + S w) index bound of
      (offset ** split) => trans (cong (o19RowPull point w) (sym split)) (trans (o19RowPullBeyond point w offset) split)
