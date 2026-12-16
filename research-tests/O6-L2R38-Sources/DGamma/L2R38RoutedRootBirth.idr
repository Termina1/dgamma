module DGamma.L2R38RoutedRootBirth

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership selects a constructor of the *actual* checked root route.
||| The output is a physical transition occurrence in the whole run with
||| its old prefix and future tail, not membership in an action word.
export
0 locateRoutedRootBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 first, cut, end : SystemState name key value world error} ->
  {0 ambient : world} -> {0 source : Registry name key value world error} ->
  {0 children : List name} -> {0 roots : List (name, Component key value world error)} ->
  (past : Transitions first (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots cut) ->
  (extra : Transitions cut end) -> {0 root : name} -> {0 component : Component key value world error} ->
  (0 at : Elem (root, component) roots) ->
  LocatedActionOccurrence (OInsert root Root component) (appendTransitions (appendTransitions past (releaseRouteTrace route)) extra)
locateRoutedRootBirth {name} {key} {world} {error} {value} ne ke past route extra {root} {component} at =
  surround (releaseRouteTrace route) (walkRelease route at)
  where
    0 prepend : {0 a, b, d : SystemState name key value world error} -> {0 rest : Transitions b d} ->
      (step : Transition a b) -> LocatedActionOccurrence (OInsert root Root component) rest ->
      LocatedActionOccurrence (OInsert root Root component) (MoreTransitions step rest)
    prepend step (MkLocatedActionOccurrence before after earlier picked tail label exact) =
      MkLocatedActionOccurrence before after (MoreTransitions step earlier) picked tail label (cong (MoreTransitions step) exact)
    0 walkRoot : {0 before, after : SystemState name key value world error} ->
      {0 items : List (name, Component key value world error)} ->
      (route : RootRoute {name} {key} {world} {error} {value} ne ke items before after) ->
      (0 at : Elem (root, component) items) -> LocatedActionOccurrence (OInsert root Root component) (rootRouteTrace route)
    walkRoot RootsDone at = absurd at
    walkRoot {before} (RootStep {middle} _ _ checked next) Here =
      MkLocatedActionOccurrence before middle NoTransitions (Fired ne ke (OInsert root Root component) OInsertTag checked)
        (rootRouteTrace next) Refl Refl
    walkRoot (RootStep actor comp checked next) (There later) =
      prepend (Fired ne ke (OInsert actor Root comp) OInsertTag checked) (walkRoot next later)
    0 walkRelease : {0 ambient : world} -> {0 source : Registry name key value world error} ->
      {0 props : List name} -> {0 items : List (name, Component key value world error)} ->
      {0 final : SystemState name key value world error} ->
      (releases : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source props items final) ->
      (0 at : Elem (root, component) items) -> LocatedActionOccurrence (OInsert root Root component) (releaseRouteTrace releases)
    walkRelease (ReleasesDone roots) at = walkRoot roots at
    walkRelease (ReleaseStep actor checked later) at =
      prepend (Fired ne ke (ORemove actor) ORemoveTag checked) (walkRelease later at)
    0 surround : (middle : Transitions (MkSystemState ambient source) cut) ->
      LocatedActionOccurrence (OInsert root Root component) middle ->
      LocatedActionOccurrence (OInsert root Root component) (appendTransitions (appendTransitions past middle) extra)
    surround middle (MkLocatedActionOccurrence before after earlier picked tail label exact) =
      MkLocatedActionOccurrence before after (appendTransitions past earlier) picked (appendTransitions tail extra) label
        (trans (appendTransitionsAssociative past earlier (MoreTransitions picked (appendTransitions tail extra)))
          (trans (cong (appendTransitions past) (sym (appendTransitionsAssociative earlier (MoreTransitions picked tail) extra)))
            (trans (cong (\segment => appendTransitions past (appendTransitions segment extra)) exact)
              (sym (appendTransitionsAssociative past middle extra)))))
