module DGamma.L2R104RelocatedUnique

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R104OriginSlot
import DGamma.L2R104DestinationSlot
import DGamma.L2R104DestinationOfOrigin
import DGamma.L2R104OriginOccurrence

%default total
%unbound_implicits off

||| Pull both reached births of a name back to genuine original sites.
||| Original uniqueness equates their old positions; the inverse slot map
||| equates their reached positions. No reached uniqueness is supplied.
export
0 relocatedUnique : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) ne ke original) ->
  UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) ne ke (reachedWholeTape cut run)
relocatedUnique birth {k} cut run oldWord unique = MkUniqueRawNameInsertions samePosition
  where
    0 samePosition : (n : Nat) -> (p, q : Parent Nat) -> (c, d : Component Bool (\_ => Unit) Unit String) ->
      (left : LocatedActionOccurrence (OInsert n p c) (reachedWholeTape cut run)) ->
      (right : LocatedActionOccurrence (OInsert n q d) (reachedWholeTape cut run)) ->
      locatedActionOrdinal left = locatedActionOrdinal right
    samePosition n p q c d left right =
      case originOccurrence birth cut run oldWord (OInsert n p c) left of
        (oldLeft ** leftAt) => case originOccurrence birth cut run oldWord (OInsert n q d) right of
          (oldRight ** rightAt) =>
            trans (sym (destinationOfOrigin k (locatedActionOrdinal left)))
              (trans (cong (destinationSlot k) (trans (sym leftAt)
                (trans (uniqueInsertionPosition unique n p q c d oldLeft oldRight) rightAt)))
                (destinationOfOrigin k (locatedActionOrdinal right)))
