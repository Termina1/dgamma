module DGamma.L2R67SingletonRemoval

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix

%default total
%unbound_implicits off

||| Recover the literal one-edge checked Remove prefix from a singleton
||| route. The target is the actual delete successor, not a supplied state.
export
0 singletonRemoval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} ->
  {source : Registry name key value world error} -> {child : name} ->
  {roots : List (name, Component key value world error)} ->
  {last : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source [child] roots last) ->
  (edge : Transition (the (SystemState name key value world error) (MkSystemState ambient source))
    (MkSystemState ambient (deleteBinding @{ne} child source)) **
    (transitionAction edge = ORemove child, nativeRemovalPrefix route = MoreTransitions edge NoTransitions))
singletonRemoval {ne} {ke} (ReleaseStep child checked (ReleasesDone _)) =
  (Fired ne ke (ORemove child) ORemoveTag checked ** (Refl, Refl))
