module DGamma.L2R17LexIterations

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.Num
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R2SmallExecution
import DGamma.L2R3BarrierStates
import DGamma.L2R3BarrierExecution
import DGamma.L2R3BundlePhaseStates
import DGamma.L2R3BundlePhase
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6IterationFixtures
import DGamma.L2R10OrdinalData
import DGamma.L2R17LexMeasure
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native one-step and two-step positive fixtures, evaluated on exactly
||| the checked trails of the prior iteration corpus, not replayed guesses.
public export
0 nativeLexFixtureWords :
  (toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (singleBeforeTrail iterationFixtures)),
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (singleAfterTrail iterationFixtures)),
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleBeforeTrail iterationFixtures)),
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleMiddleTrail iterationFixtures)),
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) (bundleAfterTrail iterationFixtures))) =
  ([1], [0], [1, 1], [0, 1], [0, 0])
nativeLexFixtureWords = Refl

||| Numeric companions to the existing native positive fixture iterations.
||| The bundle settles its first coordinate before decreasing the second.
public export
0 nativeLexFixtureIterations :
  (LexVectorIteration [1] [0], LexVectorIteration [1, 1] [0, 0])
nativeLexFixtureIterations =
  (LexVectorMove (ExternalEarlierLess (LTESucc LTEZero)) (LexVectorDone [0]),
   LexVectorMove {middle = [0, 1]} (ExternalEarlierLess (LTESucc LTEZero))
     (LexVectorMove (ExternalEarlierEqual (ExternalEarlierLess (LTESucc LTEZero)))
       (LexVectorDone [0, 0])))
