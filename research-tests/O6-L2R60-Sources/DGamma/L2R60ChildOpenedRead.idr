module DGamma.L2R60ChildOpenedRead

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
import DGamma.L2R34Protocol
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildFrame

import DGamma.CP3
import DGamma.L2R27Program
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import DGamma.L2R44SourceChoice
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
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
import DGamma.L2R57ChildLife
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R58PublisherChildTape

%default total
%unbound_implicits off

||| Read the supplied Child3 Begin's exact opened row, not just its later
||| activity bit. Its program is empty; it has no reachable iterator stage.
export
0 childOpenedRead : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (four : PublishedRootLife 4 True (pubEnd five)) ->
  (opened : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 began : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 3) (pubEnd four) =
    Just (LBeginTag, opened)) ->
  lookupFiber @{fst fixtureDictionaries} 3 (registry opened) = Just
    (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Reloading [] id EmptyView))
childOpenedRead actual five four opened began =
  emptyLeafOpeningLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (ChildOf 0)
    (MkCoeffectSpec [] UniqueNil) (pubEnd four) (childFreshAfterPublishers actual five four)
    (MkCheckedEarlyApplication opened began)
