module DGamma.L2R59OpenedFourOnReturn

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R56OpenedFour

%default total
%unbound_implicits off

||| Read Root4's nonempty iterator at the real checked opening on a
||| reached publisher route. The two checked LBegin equations identify
||| the state with pubOpened, not with a guessed snapshot.
export
0 openedFourRowOnReturn : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  lookupFiber @{fst fixtureDictionaries} 4 (registry (pubOpened secondLife)) = Just
    (setFiberLifecycle (freshFiber (publishingRoot True) Root) (Reloading [publishingStep True] id EmptyView))
openedFourRowOnReturn route firstLife secondLife =
  case rootFourOpensAfterFive route firstLife of
    (opening ** found) => replace {p = \state => lookupFiber @{fst fixtureDictionaries} 4 (registry state) = Just openCell}
      (cong snd (justInjective (trans (sym (earlyApplicationChecked opening)) (pubBegan secondLife)))) found
  where
    0 openCell : Fiber Nat Bool (\_ => Unit) Unit String
    openCell = setFiberLifecycle (freshFiber (publishingRoot True) Root) (Reloading [publishingStep True] id EmptyView)
