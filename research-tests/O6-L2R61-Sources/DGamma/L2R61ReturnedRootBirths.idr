module DGamma.L2R61ReturnedRootBirths

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R59PlaceSecondRoutedRoot
import DGamma.L2R60ReturnedPreRootPhysicalCut
import DGamma.L2R61FirstRoutedBirth

import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R30RoutedReleaseEpisode
import Data.List.Quantifiers
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R53ReplaceRootSuffix

%default total
%unbound_implicits off

||| The actual reordered Remove prefix gives the two physical root inputs.
||| Root5's earliestness uses Root4 as a real external barrier. Root4's
||| earliestness is not asserted here, only its checked declaration guard.
export
0 returnedRootBirths : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (future : Transitions (canonicalDestination publishingReadySource actual) last) ->
  (four : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True))
    (appendTransitions (canonicalWhole publishingReadySource actual) future) **
   five : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False))
    (appendTransitions (canonicalWhole publishingReadySource actual) future) **
    (locatedActionOrdinal four = 12, locatedActionOrdinal five = 13,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 4 (registry (actionBeforeState four)) = Nothing,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 5 (registry (actionBeforeState five)) = Nothing,
     DGamma.CP3.rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit)
       (snd fixtureDictionaries) (publishingRoot True) (actionBeforeState four) = True,
     EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit)
       (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (canonicalWhole publishingReadySource actual) future) 5 (publishingRoot False) five))
returnedRootBirths actual {last} future = case returnedPreRootPhysicalCut actual of
  (cut ** prior ** roots ** (same, count)) =>
    replace {p = Result} (sym same) (readBirths cut prior roots count)
  where
    0 Result : Transitions (siblingState 0) (canonicalDestination publishingReadySource actual) -> Type
    Result base =
      (four : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True)) (appendTransitions base future) **
       five : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False)) (appendTransitions base future) **
        (locatedActionOrdinal four = 12, locatedActionOrdinal five = 13,
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 4 (registry (actionBeforeState four)) = Nothing,
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 5 (registry (actionBeforeState five)) = Nothing,
         DGamma.CP3.rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit)
           (snd fixtureDictionaries) (publishingRoot True) (actionBeforeState four) = True,
         EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit)
           (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions base future) 5 (publishingRoot False) five))

    0 readBirths : (cut : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (prior : Transitions (siblingState 0) cut) ->
      (roots : RootRoute (fst fixtureDictionaries) (snd fixtureDictionaries)
        [(4, publishingRoot True), (5, publishingRoot False)] cut (canonicalDestination publishingReadySource actual)) ->
      (0 count : transitionCount prior = 12) -> Result (appendTransitions prior (rootRouteTrace roots))
    readBirths _ prior roots count = case firstRoutedBirth (fst fixtureDictionaries) (snd fixtureDictionaries)
      4 (publishingRoot True) prior roots future of
        (four ** (free, absentFour, atFour)) => case placeSecondRoutedRoot (fst fixtureDictionaries) (snd fixtureDictionaries)
          4 5 (publishingRoot True) (publishingRoot False) prior roots future of
            (five ** (earliest, absentFive, atFive)) => (four ** five **
              (trans atFour count, trans atFive (cong S count), absentFour, absentFive, free, earliest))
