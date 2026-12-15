module DGamma.L2R87RestoredReleaseAnchorPresent

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74CatalogMemberAtJoin
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74QuietExtension
import DGamma.L2R87EligibleReleaseAnchorPresent
import DGamma.L2R87RestoredPrefixRelease

%default total
%unbound_implicits off

||| Carry a real prefix hit to the restored tape. R32 transports the
||| bounded release scan even at equality. For catalog membership at
||| equality we use the actual appended Root row, not strict-prefix
||| query invariance. Earlier seed rows retain their own birth bounds.
export
0 restoredReleaseAnchorPresent :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 license : RestoredPrefixRelease actual) ->
  Not (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Nothing)
restoredReleaseAnchorPresent {first} {newEnd} actual license = dispatch license
  where
    Row : Type
    Row = RootCatalogEntry Nat Bool Unit String (\_ => Unit)

    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
      (passagePrefix (reachedPassage actual))
    base = passagePrefixTrail (reachedPassage actual)

    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
      (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
    whole = restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)

    0 moved : Row
    moved = MkRootCatalogEntry cut (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))

    0 later : List Row
    later = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual))

    0 splitRows : scanRootCatalog 0 whole = scanRootCatalog 0 base ++ moved :: later
    splitRows = newCatalogSplit (oldFamily actual) (newFamily actual) (reachedPassage actual)

    0 selectedMember : Elem moved (scanRootCatalog 0 whole)
    selectedMember = case catalogMemberAtJoin (scanRootCatalog 0 base) later moved of
      (here ** _) => replace {p = Elem moved} (sym splitRows) here

    0 keepPrefix : (seed : Row) -> (rows : List Row) -> (0 born : Elem seed rows) -> Elem seed (rows ++ moved :: later)
    keepPrefix _ [] born = absurd born
    keepPrefix _ (_ :: _) Here = Here
    keepPrefix seed (_ :: rest) (There born) = There (keepPrefix seed rest born)

    0 transferScan : (seed : Row) -> (0 bounded : LTE (catalogOrdinal seed) cut) ->
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (catalogComponent seed) 0 (catalogOrdinal seed) whole =
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (catalogComponent seed) 0 (catalogOrdinal seed) base
    transferScan seed bounded = case newQuietExtension actual of
      MkQuietExtension tail _ exact _ => overSplit tail _ whole exact
      where
        0 overSplit : (tail : Transitions (oldFamily actual 0) newEnd) -> (run : Transitions first newEnd) ->
          (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
          (0 split : appendTransitions (passagePrefix (reachedPassage actual)) tail = run) ->
          scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (catalogComponent seed) 0 (catalogOrdinal seed) trail =
          scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (catalogComponent seed) 0 (catalogOrdinal seed) base
        overSplit tail _ trail Refl = releaseScanOnNativePrefix (fst fixtureDictionaries) (snd fixtureDictionaries)
          (catalogComponent seed) (catalogOrdinal seed) (passagePrefix (reachedPassage actual)) tail base trail bounded

    0 finish : (seed : Row) -> (0 born : Elem seed (scanRootCatalog 0 whole)) ->
      (0 bounded : LTE (catalogOrdinal seed) cut) -> (release : Nat) ->
      (0 hit : Elem release (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
        (catalogComponent seed) 0 (catalogOrdinal seed) base)) ->
      Not (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) whole cut = Nothing)
    finish seed born bounded release hit = eligibleReleaseAnchorPresent (fst fixtureDictionaries) (snd fixtureDictionaries)
      whole cut seed born bounded release (replace {p = Elem release} (sym (transferScan seed bounded)) hit)

    0 dispatch : (0 witness : RestoredPrefixRelease actual) ->
      Not (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) whole cut = Nothing)
    dispatch (SelectedPrefixRelease release hit) = finish moved selectedMember (reflexive {x = cut}) release hit
    dispatch (InheritedPrefixRelease seed born release hit) = finish seed
      (replace {p = Elem seed} (sym splitRows) (keepPrefix seed (scanRootCatalog 0 base) born))
      (lteSuccLeft (catalogBirthBeforeEnd base seed born)) release hit
