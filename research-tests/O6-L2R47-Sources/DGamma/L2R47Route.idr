module DGamma.L2R47Route

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R39LeafBlock

%default total
%unbound_implicits off

||| The release/insert route adds no lifecycle actor to the ten-edge
||| sibling prefix. Its checked route, not its actor word, gives coverage.
export
0 coverRoutedPrefix : {0 rs : List Nat} ->
  {0 roots : List (Nat, Component Bool (\key => Unit) Unit String)} ->
  {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 order : List Nat} -> (0 includesParent : Elem (the Nat 0) order) ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) rs roots cut) ->
  LifecycleActorsCovered order (appendTransitions siblingPrefix (releaseRouteTrace run))
coverRoutedPrefix {order} includesParent run =
  appendNativeCoverage (siblingPrefixCovered includesParent) (releaseRouteCovered order run)

||| Close coverage over three actually checked singleton lives in their
||| physical order; the shapes are indexed by their successive cuts.
export
0 coverWithThreeLives : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 first, cut, c3, c4, c5 : SystemState name key value world error} ->
  {0 roster : List name} -> {0 a, b, c : name} -> {0 past : Transitions first cut} ->
  (0 before : LifecycleActorsCovered roster past) ->
  (firstLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [a] cut c3) ->
  (secondLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [b] c3 c4) ->
  (thirdLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [c] c4 c5) ->
  (0 one : Elem a roster) -> (0 two : Elem b roster) -> (0 three : Elem c roster) ->
  LifecycleActorsCovered roster (appendTransitions (appendTransitions (appendTransitions past
    (leafLifeTrace ne ke firstLife)) (leafLifeTrace ne ke secondLife)) (leafLifeTrace ne ke thirdLife))
coverWithThreeLives ne ke before firstLife secondLife thirdLife one two three =
  appendNativeCoverage (appendNativeCoverage (appendNativeCoverage before
    (singletonLeafCovered ne ke one firstLife)) (singletonLeafCovered ne ke two secondLife))
    (singletonLeafCovered ne ke three thirdLife)

||| Read coverage on exactly the R45 Root5 finish, using the R44-returned
||| native route and each of the three checked singleton life spines.
export
0 returnedRootsCovered : LifecycleActorsCovered [0,3,4,5] canonicalRootsTape
returnedRootsCovered = DGamma.L2R47Route.coverWithThreeLives (fst fixtureDictionaries) (snd fixtureDictionaries)
  (coverRoutedPrefix Here siblingBARoute) canonicalNeutralLife
  (DPair.snd canonicalRoot4Life) (DPair.snd canonicalRoot5Life)
  (There Here) (There (There Here)) (There (There (There Here)))

||| A singleton footprint's sole member must be its actual actor.
export
0 noActorInOnly : {a : Type} -> {0 actor, other : a} -> (0 different : Not (actor = other)) -> Not (Elem actor [other])
noActorInOnly different Here = different Refl
noActorInOnly _ (There after) = absurd after

||| Before the neutral leaf begins, only Parent0 has lifecycle labels.
||| Every edge of the release and root insertion route is orchestration.
export
0 noEarlyOnReturnedRoute : (n : Nat) -> (0 notParent : Not (n = 0)) ->
  NoLifecycleBy n (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))
noEarlyOnReturnedRoute n notParent = noOutsideActorLife (noActorInOnly notParent) (coverRoutedPrefix Here siblingBARoute)
