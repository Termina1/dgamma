module DGamma.L2R101LiteralOriginalCatalog

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R82WordCatalog
import DGamma.L2R93PacketSlot
import DGamma.L2R100OriginalAtCut
import DGamma.L2R101CatalogAtNativeHead
import DGamma.L2R101CatalogNativeSplit
import DGamma.L2R101CatalogReadsRequests
import DGamma.L2R101CursorControls

%default total
%unbound_implicits off

||| Only the actual original five requests exclude intervening births.
||| The late Root and its suffix come from the original occurrence.
export
0 literalOriginalCatalog : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {original : Transitions a z} ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (child : Component Bool (\_ => Unit) Unit String) ->
  (0 actual : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) child, OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (0 width : transitionCount (cutSuffix cut) = 5) ->
  scanRootCatalog 0 (nativeTrailOfChain original) = scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
    MkRootCatalogEntry (ordinal + 5) root moving :: scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
literalOriginalCatalog ne ke {a} {z} {root} {moving} birth {ordinal} cut child actual width =
  trans (cong (\run => scanRootCatalog 0 (nativeTrailOfChain run)) (sym (originalAtCut birth cut)))
    (trans (catalogNativeSplit ne ke moving 0 (cutPrefix cut) (appendTransitions (cutSuffix cut) rest))
      (cong (scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++)
        (trans (cong (\off => scanRootCatalog off (nativeTrailOfChain (appendTransitions (cutSuffix cut) rest)))
          (trans (plusZeroRightNeutral (transitionCount (cutPrefix cut))) (cutCount cut))) afterCommon)))
  where
    0 rest : Transitions (actionBeforeState birth) z
    rest = MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)

    0 noBirths : scanRootCatalog ordinal (nativeTrailOfChain (cutSuffix cut)) = []
    noBirths = trans (catalogReadsRequests ordinal (cutSuffix cut)) (cong (\word => wordCatalog ordinal (map fst word)) actual)

    0 afterCommon : scanRootCatalog ordinal (nativeTrailOfChain (appendTransitions (cutSuffix cut) rest)) =
      MkRootCatalogEntry (ordinal + 5) root moving :: scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
    afterCommon = trans (catalogNativeSplit ne ke moving ordinal (cutSuffix cut) rest)
      (trans (cong2 (++) noBirths (cong (\off => scanRootCatalog off (nativeTrailOfChain rest))
        (trans (cong (+ ordinal) width) (plusCommutative 5 ordinal))))
        (trans (catalogAtNativeHead (ordinal + 5) (locatedTransition birth) (afterActionOccurrence birth))
          (cong (\label => rootCatalogStep (ordinal + 5) label
            (scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth)))) (locatedAction birth))))
