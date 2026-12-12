module DGamma.L2R54RawRootFive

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
import DGamma.L2R54OpenedRootFive
import DGamma.L2R54PublisherSuccess

%default total
%unbound_implicits off

||| Run the singleton raw Finish bridge on the opened state of the actual
||| ordered route. The prior table is the normalized table of the occupied
||| fiber; the next local state and inverse come from its real callback.
export
0 publisherRawFinishAtRoute : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) end (LBegin 5) LBeginTag **
   finished : SystemState Nat Bool (\_ => Unit) Unit String **
   payload : Fiber Nat Bool (\_ => Unit) Unit String **
     (lookupFiber @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal opening)) = Just
       (setFiberLifecycle (freshFiber (publishingRoot False) Root)
         (Reloading [publishingStep False] id EmptyView)),
      applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5)
        (earlyApplicationFinal opening) = Just (LFinishTag, finished),
      lookupFiber @{fst fixtureDictionaries} 5 (registry finished) = Just payload,
      isActive (fiberLifecycle payload) = True,
      lookupBinding @{snd fixtureDictionaries} False (ownedValues (fiberTable payload)) = Just (),
      dependencies (componentProvisions (fiberComponent payload)) = [False]))
publisherRawFinishAtRoute route =
  case publisherOpeningAtRoute route of
    (opening ** found) => (opening ** execute (earlyApplicationFinal opening) found)
  where
    openedCell : Fiber Nat Bool (\_ => Unit) Unit String
    openedCell = setFiberLifecycle (freshFiber (publishingRoot False) Root)
      (Reloading [publishingStep False] id EmptyView)

    0 execute : (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 5 (registry source) = Just openedCell) ->
      (finished : SystemState Nat Bool (\_ => Unit) Unit String **
       payload : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} 5 (registry source) = Just openedCell,
         applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5) source =
           Just (LFinishTag, finished),
         lookupFiber @{fst fixtureDictionaries} 5 (registry finished) = Just payload,
         isActive (fiberLifecycle payload) = True,
         lookupBinding @{snd fixtureDictionaries} False (ownedValues (fiberTable payload)) = Just (),
         dependencies (componentProvisions (fiberComponent payload)) = [False]))
    execute (MkSystemState () fibers) found =
      case publisherFalseSuccess (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
        (publisherSpec False) (ownedValues (fiberTable openedCell))) of
        (next ** undo ** (ran, installed, _)) => finish next undo ran installed
      where
        Local : Type
        Local = LocalState Bool (\_ => Unit) Unit (publisherSpec False)

        0 finish : (next : Local) -> (undo : Local -> Local) ->
          (0 ran : runStepEffect (publishingStep False) NoDepValues
            (MkLocalState () (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
              (publisherSpec False) (ownedValues (fiberTable openedCell)))) = Right (next, undo)) ->
          (0 installed : lookupBinding @{snd fixtureDictionaries} False (ownedValues (localTable next)) = Just ()) ->
          (finished : SystemState Nat Bool (\_ => Unit) Unit String **
           payload : Fiber Nat Bool (\_ => Unit) Unit String **
            (lookupFiber @{fst fixtureDictionaries} 5 fibers = Just openedCell,
             applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5) (MkSystemState () fibers) =
               Just (LFinishTag, finished),
             lookupFiber @{fst fixtureDictionaries} 5 (registry finished) = Just payload,
             isActive (fiberLifecycle payload) = True,
             lookupBinding @{snd fixtureDictionaries} False (ownedValues (fiberTable payload)) = Just (),
             dependencies (componentProvisions (fiberComponent payload)) = [False]))
        finish next undo ran installed =
          (MkSystemState (localWorld next) (replaceBinding @{fst fixtureDictionaries} 5 cell fibers) ** cell **
            (found,
             singletonFinishRaw (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (MkSystemState () fibers) openedCell
               (publishingStep False) id EmptyView NoDepValues next undo found Refl Refl ran Refl,
             lookupReplacedFiber @{fst fixtureDictionaries} 5 openedCell cell fibers found,
             Refl, installed, Refl))
          where
            cell : Fiber Nat Bool (\_ => Unit) Unit String
            cell = finishPayloadAfterEffect (snd fixtureDictionaries) openedCell id EmptyView next undo
