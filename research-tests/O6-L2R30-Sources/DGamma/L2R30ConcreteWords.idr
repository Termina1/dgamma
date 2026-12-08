module DGamma.L2R30ConcreteWords

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R28InternalSchedules
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R2SmallStates
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30ThreeReleased
import DGamma.L2R30RouteWords
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect exactly the generated endpoint of the two-hop fixture. This
||| does not compare the labels of an independently constructed second run.
export
0 tripleProducedObservations : (end : SystemState Nat Bool (\k => Unit) Unit String **
  run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (tripleCut 2))
    [2,3,1] [(4, anchorComponent True), (5, anchorComponent False)] end **
  (nativeActionWord (nativeTrailOfChain (releaseRouteTrace run)) =
    [ORemove 2, ORemove 3, ORemove 1, OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False)],
   transitionCount (releaseRouteTrace run) = 5,
   SameExternalOrchestration (fst fixtureDictionaries)
     (appendTransitions (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) (releaseRouteTrace tripleOriginal))
     (appendTransitions (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) (releaseRouteTrace run)),
   RegistryExtensional Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (tripleCut 7) end))
tripleProducedObservations = case tripleReleaseBraid of
  (end ** run ** braid) => (end ** run **
    (releaseRouteWord run, releaseRouteLength run, braidExternal (fst fixtureDictionaries) braid, braidExtensional (fst fixtureDictionaries) braid))
