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

||| Remove order and root suffix on the same native edges that the finite
||| braid certifies. Components as well as actor names are retained.
export
0 releaseRouteWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  nativeActionWord (nativeTrailOfChain (releaseRouteTrace run)) =
    map ORemove children ++ map (\item => OInsert (fst item) Root (snd item)) roots
releaseRouteWord (ReleasesDone roots) = rootRouteWord roots
releaseRouteWord (ReleaseStep child _ later) = cong (ORemove child ::) (releaseRouteWord later)

||| Return the frozen pointwise end observation in addition to the braid's
||| stronger ordered runtime equality, without equating proof states.
export
0 braidExtensional : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {hops : Nat} -> {start, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  ReleaseBraid {name} {key} {world} {error} {value} ne hops left right ->
  RegistryExtensional name key world error value ne leftEnd rightEnd
braidExtensional ne path = snapshotIntoExtensional ne _ _ (braidSnapshot path)
