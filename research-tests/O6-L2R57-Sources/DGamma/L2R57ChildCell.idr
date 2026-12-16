module DGamma.L2R57ChildCell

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

%default total
%unbound_implicits off

||| The checked Finish owns the actual updated ChildOf 0 row. Compare
||| its raw projection with the empty-Finish rule, then transport only
||| the exact lookup observation to the reached destination.
export
0 childFinishCell : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (pubEnd secondLife) (LBegin 3) LBeginTag) ->
  (finished : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opening) (LAdvance 3) LFinishTag) ->
  lookupFiber @{fst fixtureDictionaries} 3 (registry (earlyApplicationFinal finished)) = Just
    (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
childFinishCell actual firstLife secondLife opening finished = observe opening finished
  (emptyLeafOpeningLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 3
    (ChildOf 0) (MkCoeffectSpec [] UniqueNil) (pubEnd secondLife)
    (childFreshAfterPublishers actual firstLife secondLife) opening)
  where
    base : Fiber Nat Bool (\_ => Unit) Unit String
    base = freshFiber (siblingProgram []) (ChildOf 0)

    openedChild : Fiber Nat Bool (\_ => Unit) Unit String
    openedChild = setFiberLifecycle base (Reloading [] id EmptyView)

    activeChild : Fiber Nat Bool (\_ => Unit) Unit String
    activeChild = setFiberLifecycle base (Active id EmptyView)

    0 observe : {0 prior : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (opened : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) prior (LBegin 3) LBeginTag) ->
      (closed : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opened) (LAdvance 3) LFinishTag) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 3 (registry (earlyApplicationFinal opened)) = Just openedChild) ->
      lookupFiber @{fst fixtureDictionaries} 3 (registry (earlyApplicationFinal closed)) = Just activeChild
    observe opened closed found = replace
      {p = \state => lookupFiber @{fst fixtureDictionaries} 3 (registry state) = Just activeChild}
      reached
      (lookupReplacedFiber @{fst fixtureDictionaries} 3 openedChild activeChild
        (registry (earlyApplicationFinal opened)) found)
      where
        rawEnd : SystemState Nat Bool (\_ => Unit) Unit String
        rawEnd = MkSystemState (worldState (earlyApplicationFinal opened))
          (replaceBinding @{fst fixtureDictionaries} 3 activeChild (registry (earlyApplicationFinal opened)))

        0 nativeRule : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 3)
          (earlyApplicationFinal opened) = Just (LFinishTag, rawEnd)
        nativeRule = rewrite found in Refl

        0 reached : rawEnd = earlyApplicationFinal closed
        reached = cong snd (justInjective (trans (sym nativeRule)
          (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 3)
            (earlyApplicationFinal opened) (earlyApplicationFinal closed) LFinishTag (earlyApplicationChecked closed))))
