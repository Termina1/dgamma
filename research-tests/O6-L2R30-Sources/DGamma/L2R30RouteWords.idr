module DGamma.L2R30RouteWords

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R8NativeWords
import DGamma.L2R6Iteration
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read exact native labels, not just a length or a guessed root order.
export
0 rootRouteWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  nativeActionWord (nativeTrailOfChain (rootRouteTrace route)) = map (\item => OInsert (fst item) Root (snd item)) roots
rootRouteWord RootsDone = Refl
rootRouteWord {ne} {ke} (RootStep {roots = remaining} root comp _ rest) =
  cong (OInsert root Root comp ::) (rootRouteWord {ne} {ke} {roots = remaining} rest)
