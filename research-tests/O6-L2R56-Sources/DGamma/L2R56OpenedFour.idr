module DGamma.L2R56OpenedFour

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
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R56FourFrame

%default total
%unbound_implicits off

||| Open Root4 at Root5's real checked Finish destination, then read the
||| singleton Reloading cell in the actual Root4 Begin destination.
export
0 rootFourOpensAfterFive : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (life : PublishedRootLife 5 False end) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd life) (LBegin 4) LBeginTag **
   lookupFiber @{fst fixtureDictionaries} 4 (registry (earlyApplicationFinal opening)) = Just
     (setFiberLifecycle (freshFiber (publishingRoot True) Root)
       (Reloading [publishingStep True] id EmptyView)))
rootFourOpensAfterFive route life = observe found
  (o19BeginAtResolvedState (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (pubEnd life)
    (publishingRoot True) Root (fiberTable base) EmptyView found Refl
    (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5)
      (pubOpened life) (pubEnd life) LFinishTag (pubFinished life)))
  where
    base : Fiber Nat Bool (\_ => Unit) Unit String
    base = freshFiber (publishingRoot True) Root

    0 found : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd life)) = Just base
    found = snd (rootFourAcrossFive route life)

    openedCell : Fiber Nat Bool (\_ => Unit) Unit String
    openedCell = setFiberLifecycle base (Reloading [publishingStep True] id EmptyView)

    rawOpened : SystemState Nat Bool (\_ => Unit) Unit String
    rawOpened = MkSystemState (worldState (pubEnd life))
      (replaceBinding @{fst fixtureDictionaries} 4 openedCell (registry (pubEnd life)))

    0 observe :
      (0 atBase : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd life)) = Just base) ->
      (opened : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd life) (LBegin 4) LBeginTag) ->
      (result : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd life) (LBegin 4) LBeginTag **
       lookupFiber @{fst fixtureDictionaries} 4 (registry (earlyApplicationFinal result)) = Just openedCell)
    observe atBase opened = (opened ** replace
      {p = \state => lookupFiber @{fst fixtureDictionaries} 4 (registry state) = Just openedCell}
      (snd (applyActionDeterministic (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LBegin 4) (pubEnd life) (tracked atBase)
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4)
          (pubEnd life) (earlyApplicationFinal opened) LBeginTag (earlyApplicationChecked opened))))
      (lookupReplacedFiber @{fst fixtureDictionaries} 4 base openedCell (registry (pubEnd life)) atBase))
      where
        0 tracked : (0 occupied : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd life)) = Just base) ->
          applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 4) (pubEnd life) =
            Just (LBeginTag, rawOpened)
        tracked occupied = rewrite occupied in Refl
