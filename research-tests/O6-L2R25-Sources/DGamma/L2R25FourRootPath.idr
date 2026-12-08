module DGamma.L2R25FourRootPath

import Builtin
import Prelude.Basics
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
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R25FourthBirth
import DGamma.L2R25FourRootFixture
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import DGamma.L2R25StableMeasure
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native four-root exercise, independent of concrete endpoint activity.
||| It retains the actual compact result, an exact five-hop count, and all
||| physical release-frame phases on precisely the path it constructs.
export
0 fourRootFivePassages :
  (result : StableCompaction Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
    0 (\child => Either (child = 2) (child = 3)) triBase 3 (snd fourRootSource) **
    RetirePhasePath (fst triDictionaries) (snd triDictionaries) 5
      (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd fourRootSource))
      (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (compactSchedule result)))
fourRootFivePassages = finish (compactStable (fst triDictionaries) (snd triDictionaries) 3 (snd fourRootSource))
  where
    0 finish : (result : StableCompaction Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
      0 (\child => Either (child = 2) (child = 3)) triBase 3 (snd fourRootSource)) ->
      (terminal : StableCompaction Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
        0 (\child => Either (child = 2) (child = 3)) triBase 3 (snd fourRootSource) **
        RetirePhasePath (fst triDictionaries) (snd triDictionaries) 5
          (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd fourRootSource))
          (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (compactSchedule terminal)))
    finish result = (result ** replace {p = \steps => RetirePhasePath (fst triDictionaries) (snd triDictionaries) steps
      (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd fourRootSource))
      (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (compactSchedule result))}
      (trans (compactNativeCost result) (fst fourRootSourceObservations))
      (stableOnReleaseFrame {ne = fst triDictionaries} {ke = snd triDictionaries} {owner = 0} {seed = 4} {seedComp = triLeaf (Just 0)}
        triBase triReady (gRoot4 triChecks) (compactMotion result)))

||| Complete original source distances for the four distinct non-empty
||| provisions, on the literal source that starts fourRootFivePassages.
export
0 fourRootOriginalDistances :
  map (\e => rootDistance (fst triDictionaries) (snd triDictionaries)
    (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd fourRootSource))
    (catalogOrdinal e))
    (scanRootCatalog 0 (wholeStableTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)}
      triBase (gRoot4 triChecks) (snd fourRootSource))) = [0, 1, 2, 2]
fourRootOriginalDistances = trans (fullStableDistances {ne = fst triDictionaries} {ke = snd triDictionaries} {owner = 0} {seed = 4}
  {seedComp = triLeaf (Just 0)} triBase triReady (gRoot4 triChecks) (snd fourRootSource))
  (cong (\actions => 0 :: nativeDelayVector 0 actions) (snd fourRootSourceObservations))
