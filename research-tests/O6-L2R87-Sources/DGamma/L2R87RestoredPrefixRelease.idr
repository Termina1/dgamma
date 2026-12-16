module DGamma.L2R87RestoredPrefixRelease

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| One actual bounded child-release scan hit in the shared native prefix.
||| The selected row is born at the cut itself; the inherited row must be
||| a genuine earlier catalog member. Neither hit is assumed maximal.
public export
data RestoredPrefixRelease :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  RestoredPassage run root comp newEnd -> Type where
  SelectedPrefixRelease :
    {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} ->
    (0 release : Nat) ->
    (0 hit : Elem release (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passageComponent (reachedPassage actual)) 0 (transitionCount (passagePrefix (reachedPassage actual)))
      (passagePrefixTrail (reachedPassage actual)))) ->
    RestoredPrefixRelease actual
  InheritedPrefixRelease :
    {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} ->
    (0 seed : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
    (0 born : Elem seed (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))) ->
    (0 release : Nat) ->
    (0 hit : Elem release (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
      (catalogComponent seed) 0 (catalogOrdinal seed) (passagePrefixTrail (reachedPassage actual)))) ->
    RestoredPrefixRelease actual
