module DGamma.L2R54CheckedRootFive

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R54RawRootFive

%default total
%unbound_implicits off

||| Only for the certified two-root ordered suffix of a real release route:
||| turn its raw singleton Finish into a checked edge by preservation, and
||| certify both acting-owner boundaries from the actually reached cells.
export
0 publisherRootFiveLifeAtRoute : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end -> PublishedRootLife 5 False end
publisherRootFiveLifeAtRoute {end} route =
  case publisherRawFinishAtRoute route of
    (opening ** reached ** payload ** (openFound, raw, found, active, key, declared)) =>
      assemble opening reached payload openFound raw found active key declared
  where
    0 assemble :
      (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) end (LBegin 5) LBeginTag) ->
      (reached : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (payload : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 openFound : lookupFiber @{fst fixtureDictionaries} 5 (registry (earlyApplicationFinal opening)) = Just
        (setFiberLifecycle (freshFiber (publishingRoot False) Root)
          (Reloading [publishingStep False] id EmptyView))) ->
      (0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5)
        (earlyApplicationFinal opening) = Just (LFinishTag, reached)) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 5 (registry reached) = Just payload) ->
      (0 active : isActive (fiberLifecycle payload) = True) ->
      (0 installed : lookupBinding @{snd fixtureDictionaries} False (ownedValues (fiberTable payload)) = Just ()) ->
      (0 declared : dependencies (componentProvisions (fiberComponent payload)) = [False]) ->
      PublishedRootLife 5 False end
    assemble opening reached payload openFound raw found active installed declared =
      MkPublishedRootLife (earlyApplicationFinal opening) reached (earlyApplicationChecked opening)
        checked payload found active installed
        (TraceComponentsTotalStep beginEdge (MoreTransitions finishEdge NoTransitions)
          (checkedActorTableSound (fst fixtureDictionaries) (snd fixtureDictionaries) beginEdge
            (cong (actorTableTotal (snd fixtureDictionaries)) openFound))
          (TraceComponentsTotalStep finishEdge NoTransitions finishTotal TraceComponentsTotalEnd))
      where
        0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5)
          (earlyApplicationFinal opening) = Just (LFinishTag, reached)
        checked = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5)
          (earlyApplicationFinal opening) reached LFinishTag
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5)
            end (earlyApplicationFinal opening) LBeginTag (earlyApplicationChecked opening)) raw

        beginEdge : Transition end (earlyApplicationFinal opening)
        beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag
          (earlyApplicationChecked opening)

        finishEdge : Transition (earlyApplicationFinal opening) reached
        finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag checked

        0 supply : (key : Bool) -> Elem key [False] ->
          isJust (lookupBinding @{snd fixtureDictionaries} key (ownedValues (fiberTable payload))) = True
        supply _ Here = cong isJust installed
        supply _ (There later) = void (uninhabited later)

        0 finishTotal : TransitionComponentTotal (fst fixtureDictionaries) (snd fixtureDictionaries) finishEdge
        finishTotal actual observed _ =
          replace {p = ActiveFiberProvidesAll (snd fixtureDictionaries)}
            (justInjective (trans (sym found) observed))
            (\key, member => supply key (replace {p = Elem key} declared member))
