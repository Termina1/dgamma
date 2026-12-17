module DGamma.L2R56CheckedFour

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
import DGamma.L2R56RawFour

%default total
%unbound_implicits off

||| Upgrade the actual Root4 raw Finish by Preservation; certify its Begin
||| and Finish acting-owner totality on the reached cells.
export
0 rootFourLifeAfterFive : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (life : PublishedRootLife 5 False end) -> PublishedRootLife 4 True (pubEnd life)
rootFourLifeAfterFive route life =
  case rootFourRawFinishAfterFive route life of
    (opening ** reached ** payload ** (openFound, raw, found, active, key, declared)) =>
      assemble opening reached payload openFound raw found active key declared
  where
    0 assemble :
      (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd life) (LBegin 4) LBeginTag) ->
      (reached : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (payload : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 openFound : lookupFiber @{fst fixtureDictionaries} 4 (registry (earlyApplicationFinal opening)) = Just
        (setFiberLifecycle (freshFiber (publishingRoot True) Root)
          (Reloading [publishingStep True] id EmptyView))) ->
      (0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4)
        (earlyApplicationFinal opening) = Just (LFinishTag, reached)) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 4 (registry reached) = Just payload) ->
      (0 active : isActive (fiberLifecycle payload) = True) ->
      (0 installed : lookupBinding @{snd fixtureDictionaries} True (ownedValues (fiberTable payload)) = Just ()) ->
      (0 declared : dependencies (componentProvisions (fiberComponent payload)) = [True]) ->
      PublishedRootLife 4 True (pubEnd life)
    assemble opening reached payload openFound raw found active installed declared =
      MkPublishedRootLife (earlyApplicationFinal opening) reached (earlyApplicationChecked opening)
        checked payload found active installed
        (TraceComponentsTotalStep beginEdge (MoreTransitions finishEdge NoTransitions)
          (checkedActorTableSound (fst fixtureDictionaries) (snd fixtureDictionaries) beginEdge
            (cong (actorTableTotal (snd fixtureDictionaries)) openFound))
          (TraceComponentsTotalStep finishEdge NoTransitions finishTotal TraceComponentsTotalEnd))
      where
        0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4)
          (earlyApplicationFinal opening) = Just (LFinishTag, reached)
        checked = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4)
          (earlyApplicationFinal opening) reached LFinishTag
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4)
            (pubEnd life) (earlyApplicationFinal opening) LBeginTag (earlyApplicationChecked opening)) raw

        beginEdge : Transition (pubEnd life) (earlyApplicationFinal opening)
        beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) LBeginTag
          (earlyApplicationChecked opening)

        finishEdge : Transition (earlyApplicationFinal opening) reached
        finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag checked

        0 supply : (key : Bool) -> Elem key [True] ->
          isJust (lookupBinding @{snd fixtureDictionaries} key (ownedValues (fiberTable payload))) = True
        supply _ Here = cong isJust installed
        supply _ (There later) = void (uninhabited later)

        0 finishTotal : TransitionComponentTotal (fst fixtureDictionaries) (snd fixtureDictionaries) finishEdge
        finishTotal actual observed _ =
          replace {p = ActiveFiberProvidesAll (snd fixtureDictionaries)}
            (justInjective (trans (sym found) observed))
            (\key, member => supply key (replace {p = Elem key} declared member))
