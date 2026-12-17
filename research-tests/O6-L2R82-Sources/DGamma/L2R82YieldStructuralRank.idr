module DGamma.L2R82YieldStructuralRank

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankedNativeLex
import DGamma.L2R79OneCutChildInsert
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80FifthYieldGeometry
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81YieldSelectedDistance
import DGamma.L2R82PassageRankFromStrict

%default total
%unbound_implicits off

||| On the real k=1→0 Child/Root swap, the R81 selected-distance law and
||| actual passage/quietness build the full structural rank witness. No
||| replay or other guard result is manufactured: use the supplied macro
||| and the already successful four linked legs, including Begin replay.
export
0 yieldStructuralRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (completed : FirstFourPacketLegs actual) ->
  RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
    (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
yieldStructuralRank {actual} admitted completed = case oneCutChildInsert actual (mixedCut (reachedOne completed)) of
  (child ** (exact, label, _)) => replace {p = \selected => RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
      (mixedPacketTrail (reachedOne completed)) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      selected (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))} (movedRootExact actual)
    (passageRankFromStrict (fifthYieldGeometry (reachedOne completed) (exactBeginReplay completed) child exact label)
      (mixedYieldQuietExtension (reachedOne completed) (exactBeginReplay completed)) (newQuietExtension actual)
      (passagePrefixTrail (reachedPassage actual)) (mixedPacketTrail (reachedOne completed))
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) childNotRoot strictAtOrdinal)
  where
    0 childNotRoot : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (OInsert 5 (ChildOf 2) (smallComponent False) = OInsert actor Root component)
    childNotRoot actor component exact = apart (cong readParent exact)
      where
        0 readParent : Action Nat Bool (\_ => Unit) Unit String -> Parent Nat
        readParent (OInsert _ parent _) = parent
        readParent _ = Root

        0 apart : Not (ChildOf (the Nat 2) = Root)
        apart Refl impossible

    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 strictAtOrdinal : LT (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) cut)
      (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed)) (S cut))
    strictAtOrdinal = replace {p = \at => LT (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) cut)
      (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed)) at)}
      (trans (sym (plusSuccRightSucc cut 0)) (cong S (plusZeroRightNeutral cut))) (fst (yieldSelectedDistance admitted completed))
