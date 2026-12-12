module DGamma.L2R54OpenedRootFive

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R54LastRoot

%default total
%unbound_implicits off

||| Derive Begin from the final native Insert, then observe the actor on
||| the exact returned state. In particular its program really is singleton.
export
0 publisherOpeningAtRoute : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) end (LBegin 5) LBeginTag **
   lookupFiber @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal opening)) = Just
    (setFiberLifecycle (freshFiber (publishingRoot False) Root)
      (Reloading [publishingStep False] id EmptyView)))
publisherOpeningAtRoute {end} route =
  case lastPublisherInsertion route of
    (found, valid) => observe found
      (o19BeginAtResolvedState (fst fixtureDictionaries) (snd fixtureDictionaries) 5 end
        (publishingRoot False) Root (fiberTable base) EmptyView found Refl valid)
  where
    base : Fiber Nat Bool (\_ => Unit) Unit String
    base = freshFiber (publishingRoot False) Root

    openedCell : Fiber Nat Bool (\_ => Unit) Unit String
    openedCell = setFiberLifecycle base (Reloading [publishingStep False] id EmptyView)

    rawOpened : SystemState Nat Bool (\_ => Unit) Unit String
    rawOpened = MkSystemState (worldState end)
      (replaceBinding @{fst fixtureDictionaries} 5 openedCell (registry end))

    0 observe :
      (0 found : lookupFiber @{fst fixtureDictionaries} 5 (registry end) = Just base) ->
      (opened : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) end (LBegin 5) LBeginTag) ->
      (result : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) end (LBegin 5) LBeginTag **
       lookupFiber @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal result)) = Just openedCell)
    observe found opened = (opened ** replace
      {p = \state => lookupFiber @{fst fixtureDictionaries} 5 (registry state) = Just openedCell}
      (snd (applyActionDeterministic (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LBegin 5) end (tracked found)
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5)
          end (earlyApplicationFinal opened) LBeginTag (earlyApplicationChecked opened))))
      (lookupReplacedFiber @{fst fixtureDictionaries} 5 base openedCell (registry end) found))
      where
        0 tracked : (0 atBase : lookupFiber @{fst fixtureDictionaries} 5 (registry end) = Just base) ->
          applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 5) end = Just (LBeginTag, rawOpened)
        tracked atBase = rewrite atBase in Refl
