module DGamma.R225LegacyColumnBands

import DGamma.Metatheory
import DGamma.CP3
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

||| Every coordinate at or past the final end is fixed, even off-trace.
export
0 legacyColumnsPast : (start, width, height, offset : Nat) ->
  o19SitesPull (o19ColumnSites start width height) (((start + width) + height) + offset) =
    ((start + width) + height) + offset
legacyColumnsPast start width Z offset = Refl
legacyColumnsPast start width (S height) offset =
  trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height)
    (((start + width) + S height) + offset))
    (trans (cong (o19SitesPull (o19RowSites start width))
      (trans (cong (o19SitesPull (o19ColumnSites (S start) width height)) (sym liftEnd))
        (trans (legacyColumnsPast (S start) width height offset) liftEnd)))
      (trans (o19RowSitesPull start width (((start + width) + S height) + offset))
        (trans (cong (o19RowPull start width) rowEnd)
          (trans (o19RowPullBeyond start width (height + offset)) (sym rowEnd)))))
  where
    0 liftEnd : (((S start + width) + height) + offset) = (((start + width) + S height) + offset)
    liftEnd = cong (+ offset) (plusSuccRightSucc (start + width) height)
    0 rowEnd : (((start + width) + S height) + offset) = ((start + S width) + (height + offset))
    rowEnd = trans (sym liftEnd)
      (trans (cong (\p => (p + height) + offset) (plusSuccRightSucc start width))
        (sym (plusAssociative (start + S width) height offset)))

||| Turn an outside bound into the actual suffix offset used by the fold.
export
0 legacyLTEOffset : (first, ordinal : Nat) -> LTE first ordinal ->
  (offset : Nat ** first + offset = ordinal)
legacyLTEOffset first ordinal fit =
  (ordinal `minus` first ** trans (plusCommutative first (ordinal `minus` first)) (plusMinusLte first ordinal fit))

||| Coordinate laws for a single adjacent AB→BA interval, not a purported
||| single interval for a composite. Widths include the opening edges.
public export
record LegacyColumnCoordinates (coordinates : NameBijection Nat) (start, leftWidth, rightWidth : Nat) where
  constructor MkLegacyColumnCoordinates
  0 legacyBackPrefix : (k : Nat) -> LT k start -> renameBackward coordinates k = k
  0 legacyBackSuffix : (k : Nat) -> LTE ((start + leftWidth) + rightWidth) k -> renameBackward coordinates k = k
  0 legacyBackLeft : (k : Nat) -> LT k leftWidth ->
    renameBackward coordinates ((start + rightWidth) + k) = start + k
  0 legacyBackRight : (k : Nat) -> LT k rightWidth ->
    renameBackward coordinates (start + k) = (start + leftWidth) + k

||| Forward is the checked inverse of the native backward coordinate, not
||| a separately stipulated permutation table.
export
0 legacyForwardFromPull : (coordinates : NameBijection Nat) -> (original, reached : Nat) ->
  renameBackward coordinates reached = original -> renameForward coordinates original = reached
legacyForwardFromPull coordinates original reached pulled =
  trans (cong (renameForward coordinates) (sym pulled)) (renameRightInverse coordinates reached)

||| Assemble all bands from the physical backward fold. The pull equality
||| is discharged on the authentic cursor/chain in the separate producer.
export
0 legacyColumnCoordinatesFromPull : (coordinates : NameBijection Nat) -> (start, width, height : Nat) ->
  ((k : Nat) -> renameBackward coordinates k = o19SitesPull (o19ColumnSites start width height) k) ->
  LegacyColumnCoordinates coordinates start width height
legacyColumnCoordinatesFromPull coordinates start width height exact =
  MkLegacyColumnCoordinates
    (\k, bound => trans (exact k) (legacyColumnsBefore start width height k bound))
    (\k, bound => finishSuffix k (legacyLTEOffset ((start + width) + height) k bound))
    (\k, bound => trans (exact ((start + height) + k)) (legacyColumnsLeft start width height k bound))
    (\k, bound => trans (exact (start + k)) (o19ColumnRightPhysicalPull start width height k bound))
  where
    0 finishSuffix : (k : Nat) -> (offset : Nat ** ((start + width) + height) + offset = k) ->
      renameBackward coordinates k = k
    finishSuffix k (offset ** position) = trans (exact k)
      (trans (cong (o19SitesPull (o19ColumnSites start width height)) (sym position))
        (trans (legacyColumnsPast start width height offset) position))
