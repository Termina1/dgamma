module DGamma.L2R60WholeReleasePrefixCut

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R60NativeReleaseDecomposition
import DGamma.L2R60NativeRemovalPrefixCount

%default total
%unbound_implicits off

||| Produce the global physical cut just before the stored ordered root
||| spine on an actual native routed tape. The checked predecessor includes
||| the exact old prefix and native removals, not a reconstruction from count.
export
0 wholeReleasePrefixCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {start, end : SystemState name key value world error} ->
  (past : Transitions start (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end) ->
  (cut : SystemState name key value world error **
    prefixTape : Transitions start cut ** rootTail : RootRoute ne ke roots cut end **
    (appendTransitions past (releaseRouteTrace route) = appendTransitions prefixTape (rootRouteTrace rootTail),
     transitionCount prefixTape = transitionCount past + length children))
wholeReleasePrefixCut {name} {key} {world} {error} {value} {ambient} {source} {ne} {children} past route =
  case nativeReleaseDecomposition route of
    (stored ** exact) => (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source children) **
      appendTransitions past (nativeRemovalPrefix route) ** stored **
        (trans (cong (appendTransitions past) exact)
          (sym (appendTransitionsAssociative past (nativeRemovalPrefix route) (rootRouteTrace stored))),
         trans (countAppend past (nativeRemovalPrefix route)) (cong (transitionCount past +) (nativeRemovalPrefixCount route))))
  where
    0 countAppend : {a, b, c : SystemState name key value world error} -> (left : Transitions a b) ->
      (right : Transitions b c) -> transitionCount (appendTransitions left right) = transitionCount left + transitionCount right
    countAppend NoTransitions right = Refl
    countAppend (MoreTransitions _ tail) right = cong S (countAppend tail right)
