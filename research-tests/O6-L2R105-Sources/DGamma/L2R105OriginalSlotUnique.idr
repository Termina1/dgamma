module DGamma.L2R105OriginalSlotUnique

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketSlot
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105OriginalChildSite

%default total
%unbound_implicits off

||| The two exact original request words locate the same raw-name
||| insertion; their component values and edge dictionaries need not agree.
||| No statement here identifies a slot without a successful candidate.
export
0 originalSlotUnique : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 l, r : Nat} ->
  {0 nameDec : DecEq Nat} -> {0 keyDec : DecEq Bool} ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) nameDec keyDec original) ->
  (left : RootBirthAt original l) -> (lf : FiveBeforeBirth left) ->
  (lr : RelocatedTape (rootOccurrence left) (observedCut lf)) ->
  (0 lw : nativeRequests (cutSuffix (observedCut lf)) =
    (OInsert 5 (ChildOf 2) (relocatedChild lr), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (right : RootBirthAt original r) -> (rf : FiveBeforeBirth right) ->
  (rr : RelocatedTape (rootOccurrence right) (observedCut rf)) ->
  (0 rw : nativeRequests (cutSuffix (observedCut rf)) =
    (OInsert 5 (ChildOf 2) (relocatedChild rr), OInsertTag) :: cursorControls (Just OwnerBegin)) -> l = r
originalSlotUnique unique left lf lr lw right rf rr rw =
  case originalChildSite (rootOccurrence left) (observedCut lf) lr lw of
    (lc ** lk) => case originalChildSite (rootOccurrence right) (observedCut rf) rr rw of
      (rc ** rk) =>
        trans (sym (trans (ordinalDistance lf) (rootAtSlot left)))
          (trans (cong (+ 5) (trans (sym lk)
            (trans (uniqueInsertionPosition unique 5 (ChildOf 2) (ChildOf 2)
              (relocatedChild lr) (relocatedChild rr) lc rc) rk)))
            (trans (ordinalDistance rf) (rootAtSlot right)))
