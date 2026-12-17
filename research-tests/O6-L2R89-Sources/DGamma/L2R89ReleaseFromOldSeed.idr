module DGamma.L2R89ReleaseFromOldSeed

import Prelude.EqOrd
import Prelude.Interfaces
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R32PrefixCausality
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R87RestoredPrefixRelease
import DGamma.L2R88PacketCatalogSplices
import DGamma.L2R88PrefixReleaseSaturated

%default total
%unbound_implicits off

||| An eligible original seed with a genuine bounded hit in the shared
||| prefix is either inherited or the moved row. Later rows start at the
||| successor of the old query, so cannot contribute an eligible hit.
export
0 releaseFromOldSeed :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (seed : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 born : Elem seed (scanRootCatalog 0 (originalMacroTrail actual))) ->
  (0 eligible : (catalogOrdinal seed <= transitionCount (passagePrefix (reachedPassage actual)) + 5) = True) ->
  (slot : Nat) ->
  (0 hit : Elem slot (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
    (catalogComponent seed) 0 (catalogOrdinal seed) (passagePrefixTrail (reachedPassage actual)))) ->
  RestoredPrefixRelease actual
releaseFromOldSeed actual seed born eligible slot hit =
  case divide prior (moved :: later) (replace {p = Elem seed} (fst (packetCatalogSplices actual)) born) of
    Left earlier => InheritedPrefixRelease {actual} seed earlier slot hit
    Right remainder => finish seed remainder eligible hit
  where
    Row : Type
    Row = RootCatalogEntry Nat Bool Unit String (\_ => Unit)

    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 prior : List Row
    prior = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))

    0 later : List Row
    later = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual))

    0 moved : Row
    moved = MkRootCatalogEntry (cut + 5) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))

    0 divide : (xs, ys : List Row) -> (0 joined : Elem seed (xs ++ ys)) -> Either (Elem seed xs) (Elem seed ys)
    divide [] ys joined = Right joined
    divide (_ :: xs) ys Here = Left Here
    divide (_ :: xs) ys (There rest) = case divide xs ys rest of
      Left earlier => Left (There earlier)
      Right remaining => Right remaining

    0 finish : (candidate : Row) -> (0 member : Elem candidate (moved :: later)) ->
      (0 before : (catalogOrdinal candidate <= cut + 5) = True) ->
      (0 bounded : Elem slot (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
        (catalogComponent candidate) 0 (catalogOrdinal candidate) (passagePrefixTrail (reachedPassage actual)))) ->
      RestoredPrefixRelease actual
    finish _ Here _ bounded = SelectedPrefixRelease {actual} slot (replace {p = Elem slot}
      (prefixReleaseSaturated (fst fixtureDictionaries) (snd fixtureDictionaries)
        (passageComponent (reachedPassage actual)) (passagePrefixTrail (reachedPassage actual)) 5) bounded)
    finish candidate (There late) before _ = void (LTImpliesNotGTE
      (rootCatalogAtOrAfterOffset (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual)) candidate late)
      (lteReflectsLTE (catalogOrdinal candidate) (cut + 5)
        (trans (sym (leToLte (catalogOrdinal candidate) (cut + 5))) before)))
