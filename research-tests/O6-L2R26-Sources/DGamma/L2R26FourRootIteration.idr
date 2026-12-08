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
