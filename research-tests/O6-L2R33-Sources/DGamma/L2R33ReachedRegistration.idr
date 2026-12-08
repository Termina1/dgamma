module DGamma.L2R33ReachedRegistration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33RegistrationPrefix
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

export
0 rootRouteChildFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {0 source, final : SystemState name key value world error} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  All (\action => nonChildInsert action = True) (chainWord (rootRouteTrace route))
rootRouteChildFree RootsDone = []
rootRouteChildFree (RootStep _ _ _ further) = Refl :: rootRouteChildFree further

export
0 releaseRouteChildFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {0 ambient : world} -> {0 source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {0 final : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  All (\action => nonChildInsert action = True) (chainWord (releaseRouteTrace route))
releaseRouteChildFree (ReleasesDone roots) = rootRouteChildFree roots
releaseRouteChildFree (ReleaseStep _ _ later) = Refl :: releaseRouteChildFree later

||| Literal splitting of the R27 trace at the R28 shared native cut.
public export
0 registeredAfterCommon : Transitions (registeredState 7) (registeredState 12)
registeredAfterCommon = MoreTransitions (registeredEdge 7) (MoreTransitions (registeredEdge 8)
  (MoreTransitions (registeredEdge 9) (MoreTransitions (registeredEdge 10)
    (MoreTransitions (registeredEdge 11) NoTransitions))))

||| Both physical registrations at slots 2 and 4 are retained. The change
||| after the native cut includes O-Retire/O-Remove and two ROOT inserts;
||| neither child's later removal withdraws its historical generation.
export
0 reachedRegistrationCorrespondence : {0 final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  CanonicalRegistrationCorrespondence registeredRun
    (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route)) []
reachedRegistrationCorrespondence route = sharedRegistrationCorrespondence
  commonControlPrefix registeredAfterCommon (MoreTransitions (controlScheduleEdge False 0) (releaseRouteTrace route))
  (Refl :: Refl :: Refl :: Refl :: Refl :: []) (Refl :: releaseRouteChildFree route)

||| Both added native tails may vary independently and may contain new Root
||| inserts; the condition is precisely absence of generated insertions.
export
0 extendedReachedRegistration : {0 final, originalEnd, canonicalEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (originalExtra : Transitions (registeredState 12) originalEnd) ->
  (canonicalExtra : Transitions final canonicalEnd) ->
  (0 originalClean : All (\a => nonChildInsert a = True) (chainWord originalExtra)) ->
  (0 canonicalClean : All (\a => nonChildInsert a = True) (chainWord canonicalExtra)) ->
  CanonicalRegistrationCorrespondence (appendTransitions registeredRun originalExtra)
    (appendTransitions (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route)) canonicalExtra) []
extendedReachedRegistration {final} route originalExtra canonicalExtra originalClean canonicalClean =
  replace {p = \run => CanonicalRegistrationCorrespondence run target []} originalSplit
    (replace {p = \run => CanonicalRegistrationCorrespondence
      (appendTransitions commonControlPrefix (appendTransitions registeredAfterCommon originalExtra)) run []} canonicalSplit
      (sharedRegistrationCorrespondence commonControlPrefix (appendTransitions registeredAfterCommon originalExtra)
        (appendTransitions (canonicalChanged route) canonicalExtra)
        (appendChildFree registeredAfterCommon originalExtra (Refl :: Refl :: Refl :: Refl :: Refl :: []) originalClean)
        (appendChildFree (canonicalChanged route) canonicalExtra (Refl :: releaseRouteChildFree route) canonicalClean)))
  where
    0 canonicalChanged : (real : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
      [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) -> Transitions (registeredState 7) final
    canonicalChanged real = MoreTransitions (controlScheduleEdge False 0) (releaseRouteTrace real)
    0 target : Transitions (registeredState 0) canonicalEnd
    target = appendTransitions (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route)) canonicalExtra
    0 originalSplit : appendTransitions commonControlPrefix (appendTransitions registeredAfterCommon originalExtra) =
      appendTransitions registeredRun originalExtra
    originalSplit = sym (appendTransitionsAssociative commonControlPrefix registeredAfterCommon originalExtra)
    0 canonicalSplit : appendTransitions commonControlPrefix (appendTransitions (canonicalChanged route) canonicalExtra) = target
    canonicalSplit = sym (appendTransitionsAssociative commonControlPrefix (canonicalChanged route) canonicalExtra)
