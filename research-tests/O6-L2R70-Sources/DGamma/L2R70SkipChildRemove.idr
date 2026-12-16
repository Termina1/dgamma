module DGamma.L2R70SkipChildRemove

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R67SingletonRemoval
import DGamma.L2R70ChildControlInternal

%default total
%unbound_implicits off

||| Skip the actual checked singleton Remove with the ready child's
||| physical source parent. Neither route nor successor is reconstructed.
export
0 skipChildRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {owner, child : name} -> {roots : List (name, Component key value world error)} ->
  {0 routeEnd, end, a, b : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source [child] roots routeEnd) ->
  (ready : ReadyLeaf name key world error value ne owner child source) ->
  (tail : Transitions (MkSystemState ambient (deleteBinding @{ne} child source)) end) ->
  {0 other : Transitions a b} -> SameExternalOrchestration ne tail other ->
  SameExternalOrchestration ne (appendTransitions (nativeRemovalPrefix route) tail) other
skipChildRemove {ne} {ambient} {source} {owner} {child} route ready tail {other} rest =
  case singletonRemoval route of
    (edge ** (label, exact)) =>
      replace {p = \run => SameExternalOrchestration ne (appendTransitions run tail) other} (sym exact)
        (SkipLeftInternal edge tail (childControlInternal ne edge child owner (leafFiber ready)
          (leafFound ready) (leafParent ready) (Right label)) rest)
