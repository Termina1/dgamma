module DGamma.L2R60LifeOrdersKeepExternal

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Distinct checked lifecycle rosters can have literally the same
||| external input word. Consume both actual Begin/Finish spines; do not
||| identify their rosters, endpoints, or phases.
export
0 lifeOrdersKeepExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 leftRoster, rightRoster : List name} ->
  {0 left, leftEnd, right, rightEnd : SystemState name key value world error} ->
  (old : EmptyLeafLife ne ke leftRoster left leftEnd) -> (new : EmptyLeafLife ne ke rightRoster right rightEnd) ->
  SameExternalOrchestration ne (leafLifeTrace ne ke old) (leafLifeTrace ne ke new)
lifeOrdersKeepExternal {name} {key} {world} {error} {value} ne ke old new = skipOld old new
  where
    0 internal : {0 start, end : SystemState name key value world error} ->
      (edge : Transition start end) -> (0 life : isLifecycleAction (transitionAction edge) = True) ->
      RootOrchestrationStep ne edge -> Void
    internal edge life (RootInsertStep label) = case trans (sym life) (cong isLifecycleAction label) of Refl impossible
    internal edge life (RootRetireStep fiber found parent label) = case trans (sym life) (cong isLifecycleAction label) of Refl impossible
    internal edge life (RootRemoveStep fiber found parent label) = case trans (sym life) (cong isLifecycleAction label) of Refl impossible

    0 skipNew : {0 actors : List name} -> {0 first, end, untouched : SystemState name key value world error} ->
      (run : EmptyLeafLife ne ke actors first end) ->
      SameExternalOrchestration ne (NoTransitions {state = untouched}) (leafLifeTrace ne ke run)
    skipNew LeafLifeDone = SameExternalOrchestrationEnd
    skipNew {first} (LeafLifeThen {opened} {finished} actor starts ends more) =
      SkipRightInternal firstStep (MoreTransitions nextStep (leafLifeTrace ne ke more)) (internal firstStep Refl)
        (SkipRightInternal nextStep (leafLifeTrace ne ke more) (internal nextStep Refl) (skipNew more))
      where
        0 firstStep : Transition first opened
        firstStep = Fired ne ke (LBegin actor) LBeginTag starts
        0 nextStep : Transition opened finished
        nextStep = Fired ne ke (LAdvance actor) LFinishTag ends

    0 skipOld : {0 oldActors, newActors : List name} -> {0 first, end, from, to : SystemState name key value world error} ->
      (run : EmptyLeafLife ne ke oldActors first end) -> (target : EmptyLeafLife ne ke newActors from to) ->
      SameExternalOrchestration ne (leafLifeTrace ne ke run) (leafLifeTrace ne ke target)
    skipOld LeafLifeDone target = skipNew target
    skipOld {first} (LeafLifeThen {opened} {finished} actor starts ends more) target =
      SkipLeftInternal firstStep (MoreTransitions nextStep (leafLifeTrace ne ke more)) (internal firstStep Refl)
        (SkipLeftInternal nextStep (leafLifeTrace ne ke more) (internal nextStep Refl) (skipOld more target))
      where
        0 firstStep : Transition first opened
        firstStep = Fired ne ke (LBegin actor) LBeginTag starts
        0 nextStep : Transition opened finished
        nextStep = Fired ne ke (LAdvance actor) LFinishTag ends
