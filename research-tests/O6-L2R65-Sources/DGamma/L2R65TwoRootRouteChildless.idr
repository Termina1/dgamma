module DGamma.L2R65TwoRootRouteChildless

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R65RootBirthChildless

%default total
%unbound_implicits off

||| Use Preservation on this route's own removals. At its actual first
||| root birth the source absence excludes prior child pointers, and the
||| next root birth adds none. No release word is fixed here.
export
0 twoRootRouteChildless : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (first, second : name) ->
  (comp, other : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {word : List name} -> {end : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {value} {world} {error} ne ke ambient source word
    [(first, comp), (second, other)] end) ->
  (0 valid : registryWellFormed {name} {key} {value} {world} {error} @{ne} @{ke}
    (MkSystemState ambient source) = True) ->
  hasChild {name} {key} {value} {world} {error} @{ne} first (registry end) = False
twoRootRouteChildless ne ke first second comp other ambient source
  (ReleaseStep child removed tail) valid =
  twoRootRouteChildless ne ke first second comp other ambient (deleteBinding @{ne} child source) tail
    (checkedActionTargetValid ne ke (ORemove child) (MkSystemState ambient source)
      (MkSystemState ambient (deleteBinding @{ne} child source)) ORemoveTag removed)
twoRootRouteChildless ne ke first second comp other ambient source {end}
  (ReleasesDone (RootStep {middle} _ _ born (RootStep _ _ later RootsDone))) valid =
  rootBirthChildless ne ke first second other middle end later (\_ =>
    rootBirthChildless ne ke first first comp (MkSystemState ambient source) middle born
      (\absent => wellFormedAbsentHasNoChild ne ke first (MkSystemState ambient source) valid absent))
