module DGamma.L2R67CoreSevenRelease

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import DGamma.L2R3Attached
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ReleasedLeafExact
import DGamma.L2R67LocateSingletonRemoval
import DGamma.Metatheory
import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the L2R6 release witness at the same licensed native Remove,
||| including its terminal position in the actual opened owner6 core.
export
0 coreSevenRelease : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (terminal : DGamma.L2R3Attached.AttachedRelease Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 6
    (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))) (publishingRoot True) **
   transitionCount (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))) =
     S (locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence terminal)))
coreSevenRelease episode = consume core source target (leafFiber (childReady (released episode)))
  (leafFound (childReady (released episode))) (leafParent (childReady (released episode)))
  (replace {p = \fiber => Elem True (dependencies (componentProvisions (fiberComponent fiber)))}
    (sym (releasedLeafExact (released episode))) Here)
  (locateSingletonRemoval {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {child = 7}
    (childReleaseLead episode) (childRoute (released episode)) NoTransitions core (appendNoTransitionsRight core))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 source : St
    source = MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))

    0 target : St
    target = MkSystemState (releaseWorld (released episode))
      (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 core : Transitions (earlyApplicationFinal (opening episode)) target
    core = appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))

    0 consume : {a, b : St} -> (run : Transitions a b) -> (before, afterState : St) ->
      (fiber : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 7 (registry before) = Just fiber) ->
      (0 parent : fiberParent fiber = ChildOf 6) ->
      (0 shared : Elem True (dependencies (componentProvisions (fiberComponent fiber)))) ->
      (loc : LocatedActionOccurrence (ORemove 7) run **
        (actionBeforeState loc = before, actionAfterState loc = afterState, S (locatedActionOrdinal loc) = transitionCount run)) ->
      (release : DGamma.L2R3Attached.AttachedRelease Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 6 run (publishingRoot True) **
        transitionCount run = S (locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence release)))
    consume run before afterState fiber found parent shared (loc ** (sameSource, _, terminal)) =
      (DGamma.L2R3Attached.MkAttachedRelease 7 fiber loc
        (trans (cong (\state => lookupFiber @{fst fixtureDictionaries} 7 (registry state)) sameSource) found)
        parent True shared Here ** sym terminal)
