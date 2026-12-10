module DGamma.L2R35AdmittedRoute

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A root-route induction consumes the actual monitor equation for each
||| occurrence. The empty case uses only its supplied reached-source fact.
0 rootCheckCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {0 start, finish : SystemState name key value world error} ->
  RootRoute {name} {key} {world} {error} {value} ne ke roots start finish ->
  (0 starting : registryWellFormed @{ne} @{ke} start = True) -> registryWellFormed @{ne} @{ke} finish = True
rootCheckCut ne ke RootsDone starting = starting
rootCheckCut ne ke (RootStep actor component checked more) starting = rootCheckCut ne ke more
  (checkedActionTargetValid ne ke (OInsert actor Root component) _ _ OInsertTag checked)
