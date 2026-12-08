module DGamma.L2R24TripleFixture

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R21Episode
import DGamma.L2R22TripleCases
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23ChainWord
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TripleMotion
import DGamma.L2R23TripleReached
import DGamma.L2R23TwoDelay
import DGamma.L2R24MeasuredIteration
import DGamma.L2R24PhasePlacement
import Prelude.Interfaces
import Prelude.EqOrd
import Prelude.Num
import DGamma.Metatheory
import DGamma.L2R20RetireNormalize
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23TwoDelayPhases
import Decidable.Equality.Core
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exercise A26 once on the authentic generated-Child1 three-root input.
||| The other original spare-child bindings are initially seeded.
export
0 measuredAuthenticTriple : MeasuredTwoDelayReach Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
  4 5 7 0 (triLeaf (Just 0)) (triLeaf (Just 1)) (triLeaf (Just 2)) triBase (gRoot4 triChecks)
  (\bound => fst (tripleIndependentReleases bound)) (\bound => snd (tripleIndependentReleases bound)) tripleNativeCursor
measuredAuthenticTriple = constructMeasuredTwoDelay (fst triDictionaries) (snd triDictionaries)
  4 5 7 0 (triLeaf (Just 0)) (triLeaf (Just 1)) (triLeaf (Just 2)) triBase triReady (gRoot4 triChecks)
  (\bound => fst (tripleIndependentReleases bound)) (\bound => snd (tripleIndependentReleases bound)) tripleNativeCursor apart foreignThird
  where
    0 nativeFirst : chainWord (beforeSecondTrace tripleNativeCursor) = [ORetire 2]
    nativeFirst = Refl
    0 onlyChild : {n : Nat} -> [the (Action Nat Nat (\key => Unit) Unit String) (ORetire n)] = [ORetire 2] -> n = 2
    onlyChild eq = cong actionOwner (fst (consInjective eq))
    0 apart : Not (lastDelayChild (beforeSecondRun tripleNativeCursor) = 7)
    apart eq = void (uninhabited (trans (sym (onlyChild (trans (sym (singletonDelayWord (beforeSecondRun tripleNativeCursor))) nativeFirst))) eq))
    0 foreignThird : Not (the Nat 0 = 7)
    foreignThird Refl impossible
