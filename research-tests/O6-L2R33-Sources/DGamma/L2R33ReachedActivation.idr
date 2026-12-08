module DGamma.L2R33ReachedActivation

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30LicensedBraid
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import Data.DPair
import Data.List
import Decidable.Equality

import Data.Fin

%default total
%unbound_implicits off

||| Validity at a real reached root-route endpoint under the SAME dictionaries
||| retained by every checked RootStep.
0 rootRouteEndValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {0 before, final : SystemState name key value world error} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots before final) ->
  (0 valid : registryWellFormed @{ne} @{ke} before = True) -> registryWellFormed @{ne} @{ke} final = True
rootRouteEndValid ne ke RootsDone valid = valid
rootRouteEndValid ne ke (RootStep n comp checked rest) valid = rootRouteEndValid ne ke rest
  (checkedActionTargetValid ne ke (OInsert n Root comp) _ _ OInsertTag checked)

0 releaseRouteEndValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 ambient : world} -> {0 source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {0 final : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  (0 valid : registryWellFormed {name} {key} {value} {world} {error} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  registryWellFormed @{ne} @{ke} final = True
releaseRouteEndValid ne ke (ReleasesDone roots) valid = rootRouteEndValid ne ke roots valid
releaseRouteEndValid ne ke (ReleaseStep child checked rest) valid = releaseRouteEndValid ne ke rest
  (checkedActionTargetValid ne ke (ORemove child) _ _ ORemoveTag checked)

||| Real continuation of the actual A-last producer output. The original
||| snapshot equation is concrete; the other leg is the braid's own proof.
export
0 reachedReplay : (final : SystemState Nat Bool (\key => Unit) Unit String) ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (controlScheduleRun False)
    (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))) ->
  LeafActivationReplay final
reachedReplay final route braid = replayLeafActivation final
  (trans originalToFalseSnapshot (braidSnapshot braid))
  (releaseRouteEndValid (fst fixtureDictionaries) (snd fixtureDictionaries) route
    (checkedTransitionTargetValid (controlScheduleEdge False 0)))
