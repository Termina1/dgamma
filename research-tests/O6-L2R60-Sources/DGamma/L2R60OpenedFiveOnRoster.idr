module DGamma.L2R60OpenedFiveOnRoster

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
import DGamma.L2R54OpenedRootFive

%default total
%unbound_implicits off

||| Read Root5's actual pre-Finish owner cell from a checked publisher life
||| on the native release/root route. The two Begin checks share their source.
export
0 openedFiveRowOnRoster : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  lookupFiber @{fst fixtureDictionaries} 5 (registry (pubOpened firstLife)) = Just
    (setFiberLifecycle (freshFiber (publishingRoot False) Root) (Reloading [publishingStep False] id EmptyView))
openedFiveRowOnRoster route firstLife = case publisherOpeningAtRoute route of
  (opening ** found) => replace {p = \state => lookupFiber @{fst fixtureDictionaries} 5 (registry state) = Just openCell}
    (cong snd (justInjective (trans (sym (earlyApplicationChecked opening)) (pubBegan firstLife)))) found
  where
    0 openCell : Fiber Nat Bool (\_ => Unit) Unit String
    openCell = setFiberLifecycle (freshFiber (publishingRoot False) Root) (Reloading [publishingStep False] id EmptyView)
