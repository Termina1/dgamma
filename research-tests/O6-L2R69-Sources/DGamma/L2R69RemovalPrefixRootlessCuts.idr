module DGamma.L2R69RemovalPrefixRootlessCuts

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32RouteBirths
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the actual Remove prefix is rootless, not a ReleaseRoute's
||| terminal root tail. Its supplied prefix remains in every cut fact.
export
0 removalPrefixRootlessCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} ->
  {source : Registry name key value world error} -> {removed : List name} ->
  {roots : List (name, Component key value world error)} ->
  {initial, final : SystemState name key value world error} ->
  (prior : Transitions initial (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source removed roots final) ->
  NativeCutFacts (RootBirthAtCut ne ke) prior (nativeRemovalPrefix route)
removalPrefixRootlessCuts prior (ReleasesDone _) = NativeCutEnd
removalPrefixRootlessCuts {ne} {ke} prior (ReleaseStep child fired rest) =
  NativeCutStep (\_, _, same => case same of Refl impossible)
    (removalPrefixRootlessCuts (appendTransitions prior
      (MoreTransitions (Fired ne ke (ORemove child) ORemoveTag fired) NoTransitions)) rest)
