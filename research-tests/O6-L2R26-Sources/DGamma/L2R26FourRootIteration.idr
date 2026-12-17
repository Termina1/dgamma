module DGamma.L2R26FourRootIteration

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R8IterationArithmetic
import DGamma.L2R25StableMeasure
import DGamma.L2R6IterationObligations
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23CandidateWord
import DGamma.L2R25FourthBirth
import DGamma.L2R25FourRootFixture
import DGamma.L2R25StableSchedule
import DGamma.L2R25StablePhase
import DGamma.L2R26StableActivity
import DGamma.L2R26ReleasedIteration
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Observe the ACTUAL active owner at the checked release boundary.
||| The next lemma transports this one observed binding, rather than
||| evaluating the projected four-root endpoint activity by conversion.
export
0 fourRootReleaseActivity : (fiber : Fiber Nat Nat (\key => Unit) Unit String **
  (lookupFiber @{fst triDictionaries} 0 (registry (triState 5)) = Just fiber, isActive (fiberLifecycle fiber) = True))
fourRootReleaseActivity = (_ ** (Refl, Refl))

||| Original endpoint activity, obtained from the release boundary along
||| source-native foreign seed, two actual child Retires and three births.
export
0 fourRootOriginalActive : supportedActiveAt @{fst triDictionaries} 0 (snapshotAfter fourthCheckedBirth) = True
fourRootOriginalActive = case fourRootReleaseActivity of
  (fiber ** (found, active)) => activityFromObservedBinding (fst triDictionaries) 0 (snapshotAfter fourthCheckedBirth) fiber
    (stableOriginalOwnerLookup (snd fourRootSource) foreignDelay fiber
      (followForeignLabel (fst triDictionaries) 0 fiber
        (Fired {before = triState 5} {afterState = triState 6} (fst triDictionaries) (snd triDictionaries)
          (OInsert 4 Root (triLeaf (Just 0))) OInsertTag (gRoot4 triChecks))
        (OInsert 4 Root (triLeaf (Just 0))) Refl seedDistinct found)) active
  where
    0 distinctTwo : Not (the Nat 0 = 2)
    distinctTwo Refl impossible
    0 distinctThree : Not (the Nat 0 = 3)
    distinctThree Refl impossible
    0 seedDistinct : Not (the Nat 0 = 4)
    seedDistinct Refl impossible
    0 foreignDelay : (child : Nat) -> Either (child = 2) (child = 3) -> Not (0 = child)
    foreignDelay child (Left two) same = distinctTwo (trans same two)
    foreignDelay child (Right three) same = distinctThree (trans same three)

||| Four genuine rooted births starting at the checked Child1 release.
||| All original moves, terminal phase result and native CP3 coverage are
||| constructed by the arbitrary-size producer on this exact source trail.
export
0 fourRootOriginalPlacedIteration : PlacedStableIteration Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
  (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase
    (gRoot4 triChecks) (snd fourRootSource)) (transitionCount (episodePrefixTrace triReleaseEpisode))
fourRootOriginalPlacedIteration = normalizeReleasedStable (fst triDictionaries) (snd triDictionaries) 0 4
  (triLeaf (Just 0)) triReleaseEpisode triBase triReady (gRoot4 triChecks) 3 (snd fourRootSource) fourRootOriginalActive

||| Exactly FIVE original admitted moves on the four-root exercise's
||| proven placed phase result, without running a closed target comparison.
export
0 fourRootOriginalFiveMoves : iterationSteps (finiteIteration (stablePhaseResult fourRootOriginalPlacedIteration)) = 5
fourRootOriginalFiveMoves = trans (iterationStepsAtZero (finiteIteration phase) (iterationDistanceZero phase)) sourceFive
  where
    0 phase : PhaseIterationResult Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
      (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase
        (gRoot4 triChecks) (snd fourRootSource))
    phase = stablePhaseResult fourRootOriginalPlacedIteration
    0 sourceFive : totalDistance (fst triDictionaries) (snd triDictionaries)
      (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase
        (gRoot4 triChecks) (snd fourRootSource)) = 5
    sourceFive = trans (stableScalarExact {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {owner = 0}
      {seedComp = triLeaf (Just 0)} triBase triReady (gRoot4 triChecks) (snd fourRootSource)) (fst fourRootSourceObservations)
