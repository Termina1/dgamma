module DGamma.L2R62ReturnedMovedChildHistory

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionPremiseSplit
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildLife
import DGamma.L2R57ChildFrame
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61ReturnedRosterExchange
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62MovedPhysicalTotal
import DGamma.L2R39ParentStem
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildTape
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads
import DGamma.L2R60WholeReleasePrefixCut
import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix
import DGamma.CP4RuntimeBindings
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62ThreePhysicalPairs
import DGamma.L2R62ReachedHostShapes
import DGamma.L2R62PairedPublisherShapes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R61ReturnedChildPlacement
import DGamma.L2R62MovedChildReadback

%default total
%unbound_implicits off

||| On the SAME moved target, recover Child3's actual registration and
||| its no-earlier own-lifecycle law, then read the reached Active row at
||| its own Finish and after the trailing publisher. The child's history
||| is not substituted with Root4's or inferred from a snapshot alone.
export
0 returnedMovedChildHistory : (motion : ReturnedRosterExchange publishingReadySource) ->
  (cuts : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)) **
   birth : LocatedGeneratedRegistration 3 0 (siblingProgram [])
      (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))) **
     (registrationOrdinal birth = 6,
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
      (action : Action Nat Bool (\_ => Unit) Unit String) ->
        (hit : LocatedActionOccurrence action (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) ->
        isLifecycleAction action = True -> actionOwner action = 3 -> LT (registrationOrdinal birth) (locatedActionOrdinal hit),
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (secondFinish cuts)) =
        Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)),
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (exchangeEnd motion)) =
        Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))))
returnedMovedChildHistory motion = assemble (canonicalWhole publishingReadySource (exchangeActual motion))
  (exchangeFive motion) childAtFive
  (readThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))
  (returnedChildPlacement (exchangeActual motion) (exchangeTarget motion))
  where
    0 apart : Not (the Nat 3 = 4)
    apart Refl impossible

    0 childAtFive : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (pubEnd (exchangeFive motion))) =
      Just (freshFiber (siblingProgram []) (ChildOf 0))
    childAtFive = trans (sym (publisherLifeForeignCell 3 apart (exchangeFour motion)))
      (childFreshAfterPublishers (exchangeActual motion) (exchangeFive motion) (exchangeFour motion))

    0 assemble : {0 init, cut, end : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (past : Transitions init cut) -> {0 tail : Transitions cut end} ->
      (five : PublishedRootLife 5 False cut) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 3 (registry (pubEnd five)) = Just (freshFiber (siblingProgram []) (ChildOf 0))) ->
      (cuts : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4
      tail) ->
      (birth : LocatedGeneratedRegistration 3 0 (siblingProgram [])
        (appendTransitions past tail) **
       (registrationOrdinal birth = 6,
        lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
        (action : Action Nat Bool (\_ => Unit) Unit String) ->
          (hit : LocatedActionOccurrence action (appendTransitions past tail)) ->
          isLifecycleAction action = True -> actionOwner action = 3 -> LT (registrationOrdinal birth) (locatedActionOrdinal hit))) ->
      (canonicalCuts : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4
        tail **
       birth : LocatedGeneratedRegistration 3 0 (siblingProgram [])
        (appendTransitions past tail) **
        (registrationOrdinal birth = 6,
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
         (action : Action Nat Bool (\_ => Unit) Unit String) ->
           (hit : LocatedActionOccurrence action (appendTransitions past tail)) ->
           isLifecycleAction action = True -> actionOwner action = 3 -> LT (registrationOrdinal birth) (locatedActionOrdinal hit),
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry (secondFinish canonicalCuts)) =
           Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)),
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 3 (registry end) =
           Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))))
    assemble past five found cuts (birth ** (atSix, fresh, earlier)) = case movedChildReadback five found cuts of
      (mid, last) => (cuts ** birth ** (atSix, fresh, earlier, mid, last))
