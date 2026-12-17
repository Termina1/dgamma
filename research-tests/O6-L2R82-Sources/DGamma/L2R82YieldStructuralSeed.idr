module DGamma.L2R82YieldStructuralSeed

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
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
import DGamma.L2R12PhaseAccepted
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R73AcceptedAnchorSeed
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
import DGamma.L2R79OneCutChildInsert
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80FifthYieldGeometry
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81AdmittedYieldSeed
import DGamma.L2R82SelectedPassagePhaseSeed

%default total
%unbound_implicits off

||| Follow the supplied macro's real admitted restored seed to its actual
||| catalog peer on k=1. The seed's complete local predicate is accepted
||| there at the same anchor. No second global phase admission is claimed.
export
0 yieldStructuralSeed :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (completed : FirstFourPacketLegs actual) ->
  (mate : RootCatalogEntry Nat Bool Unit String (\_ => Unit) ** (slot : Nat **
    (head' (drop slot (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))) =
       Just (seedEntry (admittedYieldSeed admitted)),
     head' (drop slot (scanRootCatalog 0 (mixedPacketTrail (reachedOne completed)))) = Just mate,
     anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
       (S (transitionCount (passagePrefix (reachedPassage actual)))) = Just (anchorCut (admittedYieldSeed admitted)),
     phaseAnchorSeedCheck (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
       (MkRootCatalogEntry (S (transitionCount (passagePrefix (reachedPassage actual))))
         (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) (anchorCut (admittedYieldSeed admitted)) mate = True)))
yieldStructuralSeed {actual} admitted completed = case oneCutChildInsert actual (mixedCut (reachedOne completed)) of
  (child ** (exact, label, _)) => selectedPassagePhaseSeed
    (fifthYieldGeometry (reachedOne completed) (exactBeginReplay completed) child exact label)
    (mixedYieldQuietExtension (reachedOne completed) (exactBeginReplay completed)) (newQuietExtension actual)
    (passagePrefixTrail (reachedPassage actual)) (mixedPacketTrail (reachedOne completed))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) childNotRoot
    (anchorCut pack) (seedEntry pack) (anchorObserved pack) (seedInCatalog pack) (seedCheck pack)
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

    0 pack : AcceptedAnchorSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    pack = admittedYieldSeed admitted
