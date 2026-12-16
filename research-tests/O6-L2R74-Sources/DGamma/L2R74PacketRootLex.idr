module DGamma.L2R74PacketRootLex

import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R18PhaseLexMove
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74OldCatalogSplit
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R74PacketSuffixCatalog
import DGamma.L2R74PacketDistanceOutcome
import DGamma.L2R74PacketSelectedDistance
import DGamma.L2R74PacketEarlierDistances
import DGamma.L2R74ProjectRows
import DGamma.L2R74ProjectRowsAtJoin
import DGamma.L2R74CatalogJoinProgress
import DGamma.L2R74NativeCatalogLex

%default total
%unbound_implicits off

||| Genuine root-indexed lex descent on this exact R72 packet restoration
||| in the anchored branch. Prior coordinates are equal, and the same
||| subsequent native catalog need not have decreasing coordinates.
export
0 packetRootLex :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (anchor : Nat) ->
  (0 anchored : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor) ->
  NativeCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (passageRoot (reachedPassage actual))
packetRootLex actual@(MkRestoredPassage oldStates newStates passage _ _ _ square) anchor anchored =
  MkNativeCatalogLex (length prior + S (length later))
    (projectRows catalogRoot prior ++ (passageRoot passage :: projectRows catalogRoot later))
    (projectRows readOld prior ++ (readOld oldRow :: projectRows readOld later))
    (projectRows readNew prior ++ (readNew newRow :: projectRows readNew later))
    (trans (projectRowsAtJoin catalogRoot prior oldRow later) (cong (map catalogRoot) (sym oldSplit)))
    (trans (projectRowsAtJoin catalogRoot prior newRow later) (cong (map catalogRoot) (sym newSplit)))
    (trans (projectRowsAtJoin readOld prior oldRow later) (cong (map readOld) (sym oldSplit)))
    (trans (projectRowsAtJoin readNew prior newRow later) (cong (map readNew) (sym newSplit)))
    (catalogJoinProgress prior later (passageRoot passage) readOld readNew (readOld oldRow) (readNew newRow)
      (packetEarlierDistances actual) selectedStrict)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 prior : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    prior = scanRootCatalog 0 (passagePrefixTrail passage)

    0 later : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    later = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage)

    0 oldRow : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    oldRow = MkRootCatalogEntry (cut + 5) (passageRoot passage) (passageComponent passage)

    0 newRow : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    newRow = MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage)

    0 readOld : RootCatalogEntry Nat Bool Unit String (\_ => Unit) -> Nat
    readOld e = rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (oldPacketTrail oldStates newStates passage) (catalogOrdinal e)

    0 readNew : RootCatalogEntry Nat Bool Unit String (\_ => Unit) -> Nat
    readNew e = rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail oldStates newStates passage) (catalogOrdinal e)

    0 oldSplit : scanRootCatalog 0 (oldPacketTrail oldStates newStates passage) = prior ++ oldRow :: later
    oldSplit = trans (oldCatalogSplit oldStates newStates passage square)
      (cong (\remaining => prior ++ oldRow :: remaining) (packetSuffixCatalog oldStates newStates passage square (S (cut + 5))))

    0 newSplit : scanRootCatalog 0 (restoredPacketTrail oldStates newStates passage) = prior ++ newRow :: later
    newSplit = newCatalogSplit oldStates newStates passage

    0 selectedStrict : LT (readNew newRow) (readOld oldRow)
    selectedStrict = case replace {p = \seen => PacketDistanceOutcome seen (readOld oldRow) (readNew newRow)}
      anchored (packetSelectedDistance actual) of
        PacketAnchored _ strict _ => strict
