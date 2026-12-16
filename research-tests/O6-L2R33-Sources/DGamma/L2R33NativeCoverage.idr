module DGamma.L2R33NativeCoverage

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32LicensedWord
import DGamma.L2R33ActivationReplay
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift fully classified native labels to the indexed production coverage.
0 coverageFromNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} -> (order : List name) ->
  (run : Transitions first end) ->
  (0 each : All (\a => Either (isLifecycleAction a = False)
    (isLifecycleAction a = True, Elem (actionOwner a) order)) (chainWord run)) ->
  LifecycleActorsCovered order run
coverageFromNativeWord order NoTransitions [] = LifecycleActorsCoveredEnd
coverageFromNativeWord {name} {key} {world} {error} {value} order (MoreTransitions (Fired ne ke a tag checked) rest) (here :: later) =
  case here of
    Left orchestration => CoveredOrchestrationStep (Fired ne ke a tag checked) rest orchestration
      (coverageFromNativeWord order rest later)
    Right (life, owner) => CoveredLifecycleStep (Fired ne ke a tag checked) rest life
      (replace {p = \n => Elem n order} (sym (sameActor (Fired ne ke a tag checked))) owner)
      (coverageFromNativeWord order rest later)
  where
    0 sameActor : {0 a, b : SystemState name key value world error} -> (step : Transition a b) ->
      transitionActor step = actionOwner (transitionAction step)
    sameActor (Fired _ _ (OInsert _ _ _) _ _) = Refl
    sameActor (Fired _ _ (ORetire _) _ _) = Refl
    sameActor (Fired _ _ (ORemove _) _ _) = Refl
    sameActor (Fired _ _ (LBegin _) _ _) = Refl
    sameActor (Fired _ _ (LAdvance _) _ _) = Refl
    sameActor (Fired _ _ (LDivert _) _ _) = Refl
    sameActor (Fired _ _ (LLeave _) _ _) = Refl
    sameActor (Fired _ _ (LUnload _) _ _) = Refl

||| Before the extension, all actual lifecycle actions belong to Root0.
export
0 reachedBeforeLeafCoverage : {0 final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  LifecycleActorsCovered [0] (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))
reachedBeforeLeafCoverage route = coverageFromNativeWord [0] (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))
  (replace {p = All (\a => Either (isLifecycleAction a = False) (isLifecycleAction a = True, Elem (actionOwner a) [0]))}
    (sym (licensedALastReadsWord route))
    (Left Refl :: Right (Refl, Here) :: Left Refl :: Right (Refl, Here) :: Left Refl :: Right (Refl, Here) ::
      Left Refl :: Left Refl :: Left Refl :: Left Refl :: Left Refl :: Left Refl :: []))

||| Retain the old indexed coverage and add the two checked actor episodes.
export
0 extendReachedCoverage : {0 first, cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 past : Transitions first cut} -> (0 covered : LifecycleActorsCovered [0] past) ->
  (ext : LeafActivations cut) ->
  LifecycleActorsCovered [0,4,5] (appendTransitions past (activationTrace ext))
extendReachedCoverage LifecycleActorsCoveredEnd ext = CoveredLifecycleStep _ _ Refl (There Here)
  (CoveredLifecycleStep _ _ Refl (There Here) (CoveredLifecycleStep _ _ Refl (There (There Here))
    (CoveredLifecycleStep _ _ Refl (There (There Here)) LifecycleActorsCoveredEnd)))
extendReachedCoverage (CoveredLifecycleStep edge rest life atZero covered) ext =
  CoveredLifecycleStep edge (appendTransitions rest (activationTrace ext)) life (sameZero atZero) (extendReachedCoverage covered ext)
  where
    0 sameZero : {n : Nat} -> Elem n [0] -> Elem n [0,4,5]
    sameZero Here = Here
    sameZero (There later) = absurd later
extendReachedCoverage (CoveredOrchestrationStep edge rest other covered) ext =
  CoveredOrchestrationStep edge (appendTransitions rest (activationTrace ext)) other (extendReachedCoverage covered ext)

export
0 noOutsideActorLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} ->
  {0 run : Transitions first end} -> {actor : name} -> {order : List name} ->
  (0 apart : Not (Elem actor order)) -> LifecycleActorsCovered order run -> NoLifecycleBy actor run
noOutsideActorLife apart LifecycleActorsCoveredEnd = NoLifecycleByEnd
noOutsideActorLife {order} apart (CoveredLifecycleStep edge rest life included later) =
  NoLifecycleByStep edge rest (\_, eq => apart (replace {p = \n => Elem n order} eq included)) (noOutsideActorLife apart later)
noOutsideActorLife apart (CoveredOrchestrationStep edge rest noLife later) =
  NoLifecycleByStep edge rest (\life, _ => absurd (trans (sym noLife) life)) (noOutsideActorLife apart later)
