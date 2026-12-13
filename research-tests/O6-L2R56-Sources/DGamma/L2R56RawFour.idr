module DGamma.L2R56RawFour

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R24SingletonFinish
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R56OpenedFour
import DGamma.L2R56TrueCallback
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| Run the singleton raw Finish bridge on the actual Root4 Begin destination
||| reached only after Root5 finishes. The prior table is the normalized table of the occupied
||| fiber; the next local state and inverse come from its real callback.
export
0 rootFourRawFinishAfterFive : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (life : PublishedRootLife 5 False end) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd life) (LBegin 4) LBeginTag **
   finished : SystemState Nat Bool (\_ => Unit) Unit String **
   payload : Fiber Nat Bool (\_ => Unit) Unit String **
     (lookupFiber @{fst fixtureDictionaries} 4 (registry (earlyApplicationFinal opening)) = Just
       (setFiberLifecycle (freshFiber (publishingRoot True) Root)
         (Reloading [publishingStep True] id EmptyView)),
      applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4)
        (earlyApplicationFinal opening) = Just (LFinishTag, finished),
      lookupFiber @{fst fixtureDictionaries} 4 (registry finished) = Just payload,
      isActive (fiberLifecycle payload) = True,
      lookupBinding @{snd fixtureDictionaries} True (ownedValues (fiberTable payload)) = Just (),
      dependencies (componentProvisions (fiberComponent payload)) = [True]))
rootFourRawFinishAfterFive route life =
  case rootFourOpensAfterFive route life of
    (opening ** found) => (opening ** execute (earlyApplicationFinal opening) found)
  where
    openedCell : Fiber Nat Bool (\_ => Unit) Unit String
    openedCell = setFiberLifecycle (freshFiber (publishingRoot True) Root)
      (Reloading [publishingStep True] id EmptyView)

    0 execute : (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 4 (registry source) = Just openedCell) ->
      (finished : SystemState Nat Bool (\_ => Unit) Unit String **
       payload : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} 4 (registry source) = Just openedCell,
         applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4) source =
           Just (LFinishTag, finished),
         lookupFiber @{fst fixtureDictionaries} 4 (registry finished) = Just payload,
         isActive (fiberLifecycle payload) = True,
         lookupBinding @{snd fixtureDictionaries} True (ownedValues (fiberTable payload)) = Just (),
         dependencies (componentProvisions (fiberComponent payload)) = [True]))
    execute (MkSystemState () fibers) found =
      case publisherTrueSuccess (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
        (publisherSpec True) (ownedValues (fiberTable openedCell))) of
        (next ** undo ** (ran, installed, _)) => finish next undo ran installed
      where
        Local : Type
        Local = LocalState Bool (\_ => Unit) Unit (publisherSpec True)

        0 finish : (next : Local) -> (undo : Local -> Local) ->
          (0 ran : runStepEffect (publishingStep True) NoDepValues
            (MkLocalState () (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
              (publisherSpec True) (ownedValues (fiberTable openedCell)))) = Right (next, undo)) ->
          (0 installed : lookupBinding @{snd fixtureDictionaries} True (ownedValues (localTable next)) = Just ()) ->
          (finished : SystemState Nat Bool (\_ => Unit) Unit String **
           payload : Fiber Nat Bool (\_ => Unit) Unit String **
            (lookupFiber @{fst fixtureDictionaries} 4 fibers = Just openedCell,
             applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4) (MkSystemState () fibers) =
               Just (LFinishTag, finished),
             lookupFiber @{fst fixtureDictionaries} 4 (registry finished) = Just payload,
             isActive (fiberLifecycle payload) = True,
             lookupBinding @{snd fixtureDictionaries} True (ownedValues (fiberTable payload)) = Just (),
             dependencies (componentProvisions (fiberComponent payload)) = [True]))
        finish next undo ran installed =
          (MkSystemState (localWorld next) (replaceBinding @{fst fixtureDictionaries} 4 cell fibers) ** cell **
            (found,
             singletonFinishRaw (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (MkSystemState () fibers) openedCell
               (publishingStep True) id EmptyView NoDepValues next undo found Refl Refl ran Refl,
             lookupReplacedFiber @{fst fixtureDictionaries} 4 openedCell cell fibers found,
             Refl, installed, Refl))
          where
            cell : Fiber Nat Bool (\_ => Unit) Unit String
            cell = finishPayloadAfterEffect (snd fixtureDictionaries) openedCell id EmptyView next undo
