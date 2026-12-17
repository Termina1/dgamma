module DGamma.L2R53ReadySource

import Data.Fin
import Data.List
import Decidable.Equality
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Program
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReplaceRootSuffix

%default total
%unbound_implicits off

||| The concrete states of the NEW root payloads, beginning after both
||| original removals. The checked births are established separately.
public export
publishingRootCut : Fin 3 -> SystemState Nat Bool (\_ => Unit) Unit String
publishingRootCut index = cut index
  where
  released : SystemState Nat Bool (\_ => Unit) Unit String
  released = MkSystemState () (releasedRegistry (fst fixtureDictionaries)
    (registry (siblingState 10)) [1,2])
  rootFour, rootFive : SystemState Nat Bool (\_ => Unit) Unit String
  rootFour = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4
    (freshFiber (publishingRoot True) Root) (registry released) Refl)
  rootFive = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
    (freshFiber (publishingRoot False) Root) (registry rootFour) Refl)
  cut : Fin 3 -> SystemState Nat Bool (\_ => Unit) Unit String
  cut 0 = released
  cut 1 = rootFour
  cut 2 = rootFive

||| The two original Remove checks remain the actual prefix of this route;
||| both OInsert checks use their new components (and old declared keys).
public export
0 publishingOriginalRoute : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String}
  {value = \_ => Unit} (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
  [1,2] [(4, publishingRoot True), (5, publishingRoot False)] (publishingRootCut 2)
publishingOriginalRoute = replaceReleaseRoots siblingOriginalRoute
  (RootStep {source = publishingRootCut 0} {middle = publishingRootCut 1}
    4 (publishingRoot True) Refl
    (RootStep {source = publishingRootCut 1} {middle = publishingRootCut 2}
      5 (publishingRoot False) Refl RootsDone))

||| This input keeps the real cut-10 ready roster and literal parent stem.
||| The only changed payloads are the two checked root insertions.
public export
0 publishingReadySource : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
  {ambient = ()} {source = registry (siblingState 10)} {roots = [(5, publishingRoot False)]}
  {initial = siblingState 0} siblingParentStem [1,2] (publishingRootCut 2)
publishingReadySource = MkReadyReleaseSource {initial = siblingState 0} {stem = siblingParentStem}
  publishingOriginalRoute (sourceRoster siblingReadySource)
  (sourceValid siblingReadySource) (noEarlierRemove siblingReadySource)
