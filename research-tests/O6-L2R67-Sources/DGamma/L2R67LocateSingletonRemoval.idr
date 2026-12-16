module DGamma.L2R67LocateSingletonRemoval

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R67SingletonRemoval

%default total
%unbound_implicits off

||| Lift the checked singleton Remove with its exact endpoints and physical
||| exclusive cut, on the whole tape whose supplied split is authenticated.
export
0 locateSingletonRemoval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} ->
  {source : Registry name key value world error} -> {child : name} ->
  {roots : List (name, Component key value world error)} ->
  {first, routeEnd, last : SystemState name key value world error} ->
  (prior : Transitions first (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source [child] roots routeEnd) ->
  (tail : Transitions (MkSystemState ambient (deleteBinding @{ne} child source)) last) ->
  (whole : Transitions first last) ->
  (0 split : appendTransitions (appendTransitions prior (nativeRemovalPrefix route)) tail = whole) ->
  (removed : LocatedActionOccurrence (ORemove child) whole **
    (actionBeforeState removed = MkSystemState ambient source,
     actionAfterState removed = MkSystemState ambient (deleteBinding @{ne} child source),
     S (locatedActionOrdinal removed) = transitionCount (appendTransitions prior (nativeRemovalPrefix route))))
locateSingletonRemoval {ne} {ambient} {source} {child} prior route tail whole split =
  case singletonRemoval route of
    (edge ** (label, exact)) =>
      (MkLocatedActionOccurrence (MkSystemState ambient source) (MkSystemState ambient (deleteBinding @{ne} child source))
        prior edge tail label
        (trans (sym (appendTransitionsAssociative prior (MoreTransitions edge NoTransitions) tail))
          (trans (cong (\part => appendTransitions (appendTransitions prior part) tail) (sym exact)) split)) **
        (Refl, Refl, sym (trans
          (cong (\part => transitionCount (appendTransitions prior part)) exact)
          (trans (releaseAppendCount prior (MoreTransitions edge NoTransitions))
            (trans (sym (plusSuccRightSucc (transitionCount prior) 0))
              (cong S (plusZeroRightNeutral (transitionCount prior))))))))
