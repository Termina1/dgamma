module DGamma.L2R30ReleaseRoutes

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Native, ordered root births. The index fixes names AND components;
||| both the evaluator dictionary and checked tag stay visible to consumers.
public export
data RootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> List (name, Component key value world error) ->
  SystemState name key value world error -> SystemState name key value world error -> Type where
  RootsDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {state : SystemState name key value world error} ->
    RootRoute {name} {key} {world} {error} {value} ne ke [] state state
  RootStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {source, middle, final : SystemState name key value world error} ->
    {roots : List (name, Component key value world error)} ->
    (root : name) -> (comp : Component key value world error) ->
    (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) source = Just (OInsertTag, middle)) ->
    RootRoute {name} {key} {world} {error} {value} ne ke roots middle final ->
    RootRoute {name} {key} {world} {error} {value} ne ke ((root, comp) :: roots) source final

public export
rootRouteTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  RootRoute {name} {key} {world} {error} {value} ne ke roots source final -> Transitions source final
rootRouteTrace RootsDone = NoTransitions
rootRouteTrace {ne} {ke} (RootStep root comp checked rest) =
  MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) (rootRouteTrace rest)

||| Read only the source and end observations; every successor is obtained
||| by replay of that original RootStep at the newly reached state.
export
0 replayRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} -> (current : SystemState name key value world error) ->
  (original : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  (0 same : runtimeSnapshot source = runtimeSnapshot current) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} current = True) ->
  (end : SystemState name key value world error **
    route : RootRoute {name} {key} {world} {error} {value} ne ke roots current end **
    (SameExternalOrchestration ne (rootRouteTrace original) (rootRouteTrace route),
     runtimeSnapshot final = runtimeSnapshot end))
replayRootRoute ne ke current RootsDone same valid = (current ** RootsDone ** (SameExternalOrchestrationEnd, same))
replayRootRoute ne ke {source} current (RootStep {middle} root comp checked rest) same valid =
  case checkedAcrossSnapshot ne ke (OInsert root Root comp) OInsertTag source middle current checked same valid of
    MkCheckedSnapshotStep next now exact =>
      case replayRootRoute ne ke next rest (sym exact)
        (checkedActionTargetValid ne ke (OInsert root Root comp) current next OInsertTag now) of
        (end ** route ** (ext, snaps)) =>
          (end ** RootStep root comp now route ** (MatchExternalInput (OInsert root Root comp)
            (Fired ne ke (OInsert root Root comp) OInsertTag checked) (rootRouteTrace rest) (RootInsertStep Refl)
            (Fired ne ke (OInsert root Root comp) OInsertTag now) (rootRouteTrace route) (RootInsertStep Refl) Refl Refl ext, snaps))

||| Native original removals, followed by checked root births. The Remove
||| successor is canonical without claiming proof irrelevance: this is the
||| exact state prescribed by the checked ORemove rule.
public export
data ReleaseRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> world -> Registry name key value world error ->
  List name -> List (name, Component key value world error) -> SystemState name key value world error -> Type where
  ReleasesDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
    {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
    RootRoute {name} {key} {world} {error} {value} ne ke roots (MkSystemState ambient source) final ->
    ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source [] roots final
  ReleaseStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
    {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
    (child : name) ->
    (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove child)
      (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} child source))) ->
    ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient (deleteBinding @{ne} child source) children roots final ->
    ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (child :: children) roots final

public export
releaseRouteTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final ->
  Transitions (MkSystemState ambient source) final
releaseRouteTrace (ReleasesDone roots) = rootRouteTrace roots
releaseRouteTrace {ne} {ke} (ReleaseStep child checked tail) =
  MoreTransitions (Fired ne ke (ORemove child) ORemoveTag checked) (releaseRouteTrace tail)

||| Exact arithmetic of the observable route. The route is indexed by the
||| original ordered root list, not by an unordered set of effects.
export
0 rootRouteLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  transitionCount (rootRouteTrace route) = length roots
rootRouteLength RootsDone = Refl
rootRouteLength (RootStep _ _ _ rest) = cong S (rootRouteLength rest)

export
0 releaseRouteLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  transitionCount (releaseRouteTrace run) = length children + length roots
releaseRouteLength (ReleasesDone roots) = rootRouteLength roots
releaseRouteLength (ReleaseStep _ _ tail) = cong S (releaseRouteLength tail)

||| Dependent one-head view over abstract state/reader indices. The packet
||| remains literally the native input; this cannot cast proofs to a
||| different route or forget a producer dictionary.
export
0 onReleaseHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {child : name} -> {rest : List name} -> {roots : List (name, Component key value world error)} ->
  {final : SystemState name key value world error} ->
  (0 result : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (child :: rest) roots final -> Type) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (child :: rest) roots final) ->
  (0 consume : (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove child)
        (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} child source))) ->
     (tail : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient (deleteBinding @{ne} child source) rest roots final) ->
     result (ReleaseStep {source} child checked tail)) -> result route
onReleaseHead result (ReleaseStep _ checked tail) consume = consume checked tail

||| Empty Remove spine view: expose the exact already checked root route.
export
0 onReleaseBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (0 result : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source [] roots final -> Type) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source [] roots final) ->
  (0 consume : (tail : RootRoute {name} {key} {world} {error} {value} ne ke roots (MkSystemState ambient source) final) ->
     result (ReleasesDone {source} tail)) -> result route
onReleaseBoundary result (ReleasesDone tail) consume = consume tail

||| Reify the original native root check without imposing an equality of
||| proof-carrying registries or any additional relationship of states.
export
0 onRootHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root : name} -> {comp : Component key value world error} ->
  {roots : List (name, Component key value world error)} -> {source, final : SystemState name key value world error} ->
  (0 result : RootRoute {name} {key} {world} {error} {value} ne ke ((root, comp) :: roots) source final -> Type) ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((root, comp) :: roots) source final) ->
  (0 consume : (middle : SystemState name key value world error) ->
     (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) source = Just (OInsertTag, middle)) ->
     (tail : RootRoute {name} {key} {world} {error} {value} ne ke roots middle final) ->
     result (RootStep {source} root comp checked tail)) -> result route
onRootHead result (RootStep {middle} _ _ checked tail) consume = consume middle checked tail

||| Closing exactly the terminal position of a root route forces the final
||| state to be its actual last reached state, by constructor elimination.
export
0 onRootsEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {source, final : SystemState name key value world error} ->
  (0 result : (end : SystemState name key value world error) ->
    RootRoute {name} {key} {world} {error} {value} ne ke [] source end -> Type) ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke [] source final) ->
  (0 done : result source (RootsDone {state = source})) -> result final route
onRootsEnd result RootsDone done = done
