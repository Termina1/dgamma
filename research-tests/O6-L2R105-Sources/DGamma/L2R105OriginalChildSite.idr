module DGamma.L2R105OriginalChildSite

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketSlot
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R104NativeActionWord
import DGamma.L2R104NativeActionLength
import DGamma.L2R104OriginalActionWord
import DGamma.L2R104LocateActionWord
import DGamma.L2R104WordAt
import DGamma.L2R104WordAtAfterFront

%default total
%unbound_implicits off

||| Every successful original request word starts its five-edge cut at
||| the actual historical Child5 insertion, even when Child5 is later gone.
export
0 originalChildSite : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} ->
  {0 moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) =
    (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (child : LocatedActionOccurrence (OInsert 5 (ChildOf 2) (relocatedChild run)) original **
    locatedActionOrdinal child = k)
originalChildSite {root} {moving} birth {k} cut run oldWord =
  locateActionWord original (OInsert 5 (ChildOf 2) (relocatedChild run)) k atChild
  where
    0 atChild : wordAt k (nativeActionWord original) = Just (OInsert 5 (ChildOf 2) (relocatedChild run))
    atChild = trans (cong2 wordAt (sym (trans (nativeActionLength (cutPrefix cut)) (cutCount cut)))
        (originalActionWord birth cut run oldWord))
      (trans (cong (\slot => wordAt slot (nativeActionWord (cutPrefix cut) ++
          (OInsert 5 (ChildOf 2) (relocatedChild run) :: LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 ::
            OInsert root Root moving :: nativeActionWord (afterActionOccurrence birth))))
          (sym (plusZeroRightNeutral (length (nativeActionWord (cutPrefix cut))))))
        (wordAtAfterFront (nativeActionWord (cutPrefix cut))
          (OInsert 5 (ChildOf 2) (relocatedChild run) :: LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 ::
            OInsert root Root moving :: nativeActionWord (afterActionOccurrence birth)) 0))
