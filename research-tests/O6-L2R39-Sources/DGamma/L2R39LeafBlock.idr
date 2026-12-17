module DGamma.L2R39LeafBlock

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Exclude an actor from a genuinely checked leaf lifespine. This reads
||| actual source actions, including each singleton Begin and Finish.
export
0 noOutsideLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (who : name) -> (0 outside : Not (Elem who roster)) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster start end) ->
  NoLifecycleBy who (leafLifeTrace ne ke life)
noOutsideLeafLife ne ke who outside LeafLifeDone = NoLifecycleByEnd
noOutsideLeafLife ne ke who outside (LeafLifeThen {later = actors} actor begins closes rest) =
  NoLifecycleByStep _ _ (\_, eq => apart eq)
    (NoLifecycleByStep _ _ (\_, eq => apart eq)
      (noOutsideLeafLife ne ke who (\p => outside (There p)) rest))
  where
    0 apart : Not (actor = who)
    apart eq = outside (replace {p = \n => Elem n (actor :: actors)} eq Here)

||| A window selected by a real singleton Begin/Finish and a separate
||| physical future. Opening-installedness is derived from the native
||| Finish source. The finish cell and final activity are independent.
public export
0 positionSingletonLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {0 first, start, finish, end : SystemState name key value world error} ->
  (past : Transitions first start) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start finish) ->
  (future : Transitions finish end) ->
  (0 noEarly : NoLifecycleBy actor past) -> (0 noLate : NoLifecycleBy actor future) ->
  (0 finishInstalled : installedAt @{ne} actor finish = True) ->
  (0 finalActive : supportedActiveAt @{ne} actor end = True) ->
  LocatedOpenEpisodeBlock name key world error value ne ke actor
    (appendTransitions past (appendTransitions (leafLifeTrace ne ke life) future))
positionSingletonLeaf ne ke _ {start} past
    (LeafLifeThen {opened} {finished} who begins closes LeafLifeDone) future noEarly noLate finishInstalled finalActive =
  MkLocatedOpenEpisodeBlock start opened finished past (MkBeginStep begins) body
    (InstalledStep (LAdvance who) LFinishTag closes NoTransitions openedInstalled (InstalledEnd finishInstalled))
    (ActorWithoutForcedRoots body (CoreLifecycleStep finishEdge NoTransitions Refl Refl CoreLifecycleEnd))
    future noEarly noLate finalActive Refl
  where
    0 finishEdge : Transition opened finished
    finishEdge = Fired ne ke (LAdvance who) LFinishTag closes
    0 body : Transitions opened finished
    body = MoreTransitions finishEdge NoTransitions
    0 openedInstalled : installedAt @{ne} who opened = True
    openedInstalled = lAdvanceStartsInstalled ne ke who opened finished LFinishTag
      (checkedActionProjects ne ke (LAdvance who) opened finished LFinishTag closes)

||| Re-expose the same physical cuts in another association of the same
||| trace. Only the decomposition equation changes; all data is retained.
public export
0 reframePhysicalBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 start, end : SystemState name key value world error} ->
  {0 old, next : Transitions start end} ->
  (oldBlock : LocatedOpenEpisodeBlock name key world error value ne ke actor old) ->
  (0 sameTrace : old = next) ->
  LocatedOpenEpisodeBlock name key world error value ne ke actor next
reframePhysicalBlock oldBlock sameTrace = MkLocatedOpenEpisodeBlock
  (blockPreStart oldBlock) (blockStart oldBlock) (blockEnd oldBlock) (traceBeforeBlock oldBlock)
  (blockOpening oldBlock) (blockBody oldBlock) (blockBodyInstalled oldBlock) (blockActorOnly oldBlock)
  (traceAfterBlock oldBlock) (noEarlierLifecycle oldBlock) (noLaterLifecycle oldBlock) (blockActiveAtFinal oldBlock)
  (trans (blockDecomposition oldBlock) sameTrace)

||| The two real edges of a singleton packet both cover its own actor.
export
0 singletonLeafCovered : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 actor : name} -> {0 order : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (0 included : Elem actor order) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start end) ->
  LifecycleActorsCovered order (leafLifeTrace ne ke life)
singletonLeafCovered ne ke included (LeafLifeThen _ _ _ LeafLifeDone) =
  CoveredLifecycleStep _ _ Refl included (CoveredLifecycleStep _ _ Refl included LifecycleActorsCoveredEnd)
