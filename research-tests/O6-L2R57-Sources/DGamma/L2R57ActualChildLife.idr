module DGamma.L2R57ActualChildLife

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R44CanonicalRun
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R57ChildFrame

import DGamma.L2R34Protocol

import DGamma.CP3
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R30ReleaseRoutes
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
import DGamma.L2R35LeafSuffix
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R56PublisherWindows
import DGamma.L2R56RoutedPublishers
import DGamma.L2R44CanonicalCompare
import DGamma.L2R45RouteFrame
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R33LeafBlocks
import DGamma.L2R39CellReadback
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39LeafBlock
import DGamma.L2R47Route
import DGamma.L2R56PublisherForeignPair
import DGamma.L2R56ReturnedParentFrame
import DGamma.L2R56ReturnedParentAttachment

import DGamma.L2R35EmptyLeafRules
import DGamma.L2R57ChildOpening

import DGamma.L2R57ChildFinish

import DGamma.L2R57ChildCell
import DGamma.L2R57ChildLife

import DGamma.L2R53ReplaceRootSuffix

import DGamma.L2R34Release

%default total
%unbound_implicits off

||| Combine the actual Begin and the observed Finish. The two CP3
||| checks inspect their respective actual after-cells, not a cell
||| supplied at a guessed phase boundary.
export
0 childLifeAfterPublishers : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  ChildThreeLife (pubEnd secondLife)
childLifeAfterPublishers actual firstLife secondLife =
  assemble (childBeginsAfterPublishers actual firstLife secondLife)
  where
    0 pack : (start : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin 3) LBeginTag) ->
      (finished : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opening) (LAdvance 3) LFinishTag) ->
      (0 openedRow : lookupFiber @{fst fixtureDictionaries} 3 (registry (earlyApplicationFinal opening)) = Just
        (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Reloading [] id EmptyView))) ->
      (0 activeRow : lookupFiber @{fst fixtureDictionaries} 3 (registry (earlyApplicationFinal finished)) = Just
        (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))) ->
      ChildThreeLife start
    pack start opening finished openedRow activeRow = MkChildThreeLife (earlyApplicationFinal finished)
      (LeafLifeThen 3 (earlyApplicationChecked opening) (earlyApplicationChecked finished) LeafLifeDone)
      activeRow
      (TraceComponentsTotalStep beginEdge (MoreTransitions finishEdge NoTransitions)
        (checkedActorTableSound (fst fixtureDictionaries) (snd fixtureDictionaries) beginEdge
          (cong (actorTableTotal (snd fixtureDictionaries)) openedRow))
        (TraceComponentsTotalStep finishEdge NoTransitions
          (checkedActorTableSound (fst fixtureDictionaries) (snd fixtureDictionaries) finishEdge
            (cong (actorTableTotal (snd fixtureDictionaries)) activeRow)) TraceComponentsTotalEnd))
      where
        0 beginEdge : Transition start (earlyApplicationFinal opening)
        beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 3) LBeginTag
          (earlyApplicationChecked opening)

        0 finishEdge : Transition (earlyApplicationFinal opening) (earlyApplicationFinal finished)
        finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 3) LFinishTag
          (earlyApplicationChecked finished)

    0 atFinish : (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd secondLife) (LBegin 3) LBeginTag) ->
      (finished : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opening) (LAdvance 3) LFinishTag) ->
      ChildThreeLife (pubEnd secondLife)
    atFinish opening finished = pack (pubEnd secondLife) opening finished
      (emptyLeafOpeningLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 3
        (ChildOf 0) (MkCoeffectSpec [] UniqueNil) (pubEnd secondLife)
        (childFreshAfterPublishers actual firstLife secondLife) opening)
      (childFinishCell actual firstLife secondLife opening finished)

    0 assemble : (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd secondLife) (LBegin 3) LBeginTag) ->
      ChildThreeLife (pubEnd secondLife)
    assemble opening = atFinish opening (childFinishesAtOpening actual firstLife secondLife opening)
