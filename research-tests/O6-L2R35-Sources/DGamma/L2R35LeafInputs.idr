module DGamma.L2R35LeafInputs

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R35LeafSuffix
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| For actual leaf continuations, corresponding lifecycle edges on
||| each side are internal to the frozen external orchestration relation.
export
0 leafInputsInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 left, leftEnd, right, rightEnd : SystemState name key value world error} ->
  (leftLife : EmptyLeafLife ne ke roster left leftEnd) ->
  (rightLife : EmptyLeafLife ne ke roster right rightEnd) ->
  SameExternalOrchestration ne (leafLifeTrace ne ke leftLife) (leafLifeTrace ne ke rightLife)
leafInputsInternal {name} {key} {world} {error} {value} ne ke leftLife rightLife = skipLeft leftLife rightLife
  where
    0 rejectLife : {0 start, end : SystemState name key value world error} ->
      (edge : Transition start end) -> isLifecycleAction (transitionAction edge) = True ->
      RootOrchestrationStep ne edge -> Void
    rejectLife edge isLife (RootInsertStep label) = case trans (sym isLife) (cong isLifecycleAction label) of Refl impossible
    rejectLife edge isLife (RootRetireStep fiber found parent label) = case trans (sym isLife) (cong isLifecycleAction label) of Refl impossible
    rejectLife edge isLife (RootRemoveStep fiber found parent label) = case trans (sym isLife) (cong isLifecycleAction label) of Refl impossible
    0 skipRight : {0 actors : List name} ->
      {0 first, end, untouched : SystemState name key value world error} ->
      (run : EmptyLeafLife ne ke actors first end) ->
      SameExternalOrchestration ne (NoTransitions {state = untouched}) (leafLifeTrace ne ke run)
    skipRight LeafLifeDone = SameExternalOrchestrationEnd
    skipRight {first} {end} (LeafLifeThen {opened} {finished} actor starts ends more) =
      SkipRightInternal firstStep (MoreTransitions nextStep (leafLifeTrace ne ke more)) (rejectLife firstStep Refl)
        (SkipRightInternal nextStep (leafLifeTrace ne ke more) (rejectLife nextStep Refl) (skipRight more))
      where
        0 firstStep : Transition first opened
        firstStep = Fired ne ke (LBegin actor) LBeginTag starts
        0 nextStep : Transition opened finished
        nextStep = Fired ne ke (LAdvance actor) LFinishTag ends
    0 skipLeft : {0 leftActors, rightActors : List name} ->
      {0 first, end, from, to : SystemState name key value world error} ->
      (run : EmptyLeafLife ne ke leftActors first end) ->
      (target : EmptyLeafLife ne ke rightActors from to) ->
      SameExternalOrchestration ne (leafLifeTrace ne ke run) (leafLifeTrace ne ke target)
    skipLeft LeafLifeDone target = skipRight target
    skipLeft {first} {end} (LeafLifeThen {opened} {finished} actor starts ends more) target =
      SkipLeftInternal firstStep (MoreTransitions nextStep (leafLifeTrace ne ke more)) (rejectLife firstStep Refl)
        (SkipLeftInternal nextStep (leafLifeTrace ne ke more) (rejectLife nextStep Refl) (skipLeft more target))
      where
        0 firstStep : Transition first opened
        firstStep = Fired ne ke (LBegin actor) LBeginTag starts
        0 nextStep : Transition opened finished
        nextStep = Fired ne ke (LAdvance actor) LFinishTag ends
