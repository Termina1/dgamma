module DGamma.L2R62CoverageFromLifecycleOwners

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R62NativeLifecycleOwners

%default total
%unbound_implicits off

||| Membership of every owner in the full native lifecycle scan reflects
||| CP3's universal LifecycleActorsCovered on the original tape. This
||| establishes coverage, not placement or support linearization.
export
0 coverageFromLifecycleOwners : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} -> (order : List name) ->
  (steps : Transitions first end) ->
  All (\actor => Elem actor order) (nativeLifecycleOwners steps) -> LifecycleActorsCovered order steps
coverageFromLifecycleOwners order NoTransitions _ = LifecycleActorsCoveredEnd
coverageFromLifecycleOwners {name} {key} {world} {error} {value} order (MoreTransitions step rest) members =
  inspect (isLifecycleAction (transitionAction step)) Refl members (coverageFromLifecycleOwners order rest)
  where
    0 sameActor : {0 a, b : SystemState name key value world error} -> (edge : Transition a b) -> actionOwner (transitionAction edge) = transitionActor edge
    sameActor (Fired _ _ (OInsert _ _ _) _ _) = Refl
    sameActor (Fired _ _ (ORetire _) _ _) = Refl
    sameActor (Fired _ _ (ORemove _) _ _) = Refl
    sameActor (Fired _ _ (LBegin _) _ _) = Refl
    sameActor (Fired _ _ (LAdvance _) _ _) = Refl
    sameActor (Fired _ _ (LDivert _) _ _) = Refl
    sameActor (Fired _ _ (LLeave _) _ _) = Refl
    sameActor (Fired _ _ (LUnload _) _ _) = Refl

    0 inspect : (flag : Bool) -> (0 readFlag : isLifecycleAction (transitionAction step) = flag) ->
      (0 owners : All (\actor => Elem actor order) (nativeLifecycleOwners (MoreTransitions step rest))) ->
      (0 recurse : All (\actor => Elem actor order) (nativeLifecycleOwners rest) -> LifecycleActorsCovered order rest) ->
      LifecycleActorsCovered order (MoreTransitions step rest)
    inspect False readFlag owners recurse = CoveredOrchestrationStep step rest readFlag (recurse (quiet owners readFlag))
      where
        0 quiet : All (\actor => Elem actor order) (nativeLifecycleOwners (MoreTransitions step rest)) ->
          (0 skipped : isLifecycleAction (transitionAction step) = False) -> All (\actor => Elem actor order) (nativeLifecycleOwners rest)
        quiet prior skipped = replace {p = All (\actor => Elem actor order)} (ignore skipped) prior
          where
            0 ignore : isLifecycleAction (transitionAction step) = False ->
              nativeLifecycleOwners (MoreTransitions step rest) = nativeLifecycleOwners rest
            ignore seen = rewrite seen in Refl
    inspect True readFlag owners recurse = case showHead owners readFlag of
      included :: later => CoveredLifecycleStep step rest readFlag
        (replace {p = \actor => Elem actor order} (sameActor step) included) (recurse later)
      where
        0 showHead : All (\actor => Elem actor order) (nativeLifecycleOwners (MoreTransitions step rest)) ->
          (0 selected : isLifecycleAction (transitionAction step) = True) ->
          All (\actor => Elem actor order) (actionOwner (transitionAction step) :: nativeLifecycleOwners rest)
        showHead prior selected = replace {p = All (\actor => Elem actor order)} (include selected) prior
          where
            0 include : isLifecycleAction (transitionAction step) = True ->
              nativeLifecycleOwners (MoreTransitions step rest) = actionOwner (transitionAction step) :: nativeLifecycleOwners rest
            include seen = rewrite seen in Refl
