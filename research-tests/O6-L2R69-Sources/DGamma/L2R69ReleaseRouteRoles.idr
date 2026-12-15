module DGamma.L2R69ReleaseRouteRoles

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R69OwnerActionRole
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Native routed removals contribute one neutral physical slot each.
||| The terminal RootRoute then contributes precisely its root births.
export
0 releaseRouteRoles : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {last : SystemState name key value world error} -> {word : List name} ->
  {roots : List (name, Component key value world error)} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source word roots last) ->
  map ownerActionRole (chainWord (releaseRouteTrace route)) =
    replicate (length word) Nothing ++ map (\row => Just (Left (fst row))) roots
releaseRouteRoles (ReleasesDone tail) = rootsOnly tail
  where
    0 rootsOnly : {first, end : SystemState name key value world error} ->
      {items : List (name, Component key value world error)} ->
      (rs : RootRoute {name} {key} {world} {error} {value} ne ke items first end) ->
      map ownerActionRole (chainWord (rootRouteTrace rs)) = map (\row => Just (Left (fst row))) items
    rootsOnly RootsDone = Refl
    rootsOnly (RootStep actor component checked more) = cong (Just (Left actor) ::) (rootsOnly more)
releaseRouteRoles (ReleaseStep child checked tail) = cong (Nothing ::) (releaseRouteRoles tail)
