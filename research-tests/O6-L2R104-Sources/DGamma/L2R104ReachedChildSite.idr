module DGamma.L2R104ReachedChildSite

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R104NativeActionWord
import DGamma.L2R104NativeActionLength
import DGamma.L2R104WordAt
import DGamma.L2R104WordAtAfterFront
import DGamma.L2R104ReachedActionWord
import DGamma.L2R104LocateActionWord

%default total
%unbound_implicits off

||| Identify the actual Child5 birth after the moved Root. The full
||| occurrence is on the unmodified reached tape at k+1, not synthesized.
export
0 reachedChildSite : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  {0 birth : LocatedActionOccurrence (OInsert root Root moving) original} -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (child : LocatedActionOccurrence (OInsert 5 (ChildOf 2) (relocatedChild run)) (reachedWholeTape cut run) **
    locatedActionOrdinal child = k + 1)
reachedChildSite {root} {moving} {birth} {k} cut run =
  locateActionWord (reachedWholeTape cut run) (OInsert 5 (ChildOf 2) (relocatedChild run)) (k + 1) atChild
  where
    0 atChild : wordAt (k + 1) (nativeActionWord (reachedWholeTape cut run)) = Just (OInsert 5 (ChildOf 2) (relocatedChild run))
    atChild = trans (cong2 wordAt (cong (+ 1) (sym (trans (nativeActionLength (cutPrefix cut)) (cutCount cut))))
        (reachedActionWord cut run))
      (wordAtAfterFront (nativeActionWord (cutPrefix cut))
        (OInsert root Root moving :: OInsert 5 (ChildOf 2) (relocatedChild run) :: LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 ::
          nativeActionWord (afterActionOccurrence birth)) 1)
