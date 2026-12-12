module DGamma.L2R51RootReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R30ReleaseRoutes

%default total
%unbound_implicits off

||| Pair the independently checked root positions in the declared input
||| order. The index fixes each root name and the whole component; at each
||| occurrence its actual forward map resets that root's table.
export
0 orderedRootReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {beforeL, endL, beforeR, endR : SystemState name key value world error} ->
  (left : RootRoute {name} {key} {world} {error} {value} ne ke roots beforeL endL) ->
  (right : RootRoute {name} {key} {world} {error} {value} ne ke roots beforeR endR) ->
  RelationalReplayCorrespondence name key world error value (rootRouteTrace left) (rootRouteTrace right)
orderedRootReplay ne ke RootsDone RootsDone = MkRelationalReplayCorrespondence
  (\_, g => void (noTraceEffectGeneratorInEmpty g))
  (\_, _, g => void (noTraceEffectGeneratorInEmpty g))
  (\_, stage => void (noIteratorStageInEmpty stage))
  (\_, stage, _ => void (noIteratorStageInEmpty stage))
orderedRootReplay {name} {key} {world} {error} {value} ne ke {beforeL} {beforeR}
    (RootStep {middle = nextL} root comp checkedL tailL)
    (RootStep {middle = nextR} _ _ checkedR tailR) =
  r97AppendRelationalReplayCorrespondence
    (MoreTransitions (Fired {before = beforeL} {afterState = nextL} ne ke (OInsert root Root comp) OInsertTag checkedL) NoTransitions) (rootRouteTrace tailL)
    (MoreTransitions (Fired {before = beforeR} {afterState = nextR} ne ke (OInsert root Root comp) OInsertTag checkedR) NoTransitions) (rootRouteTrace tailR)
    (singletonNonAdvanceRAR ne ke (OInsert root Root comp) OInsertTag beforeL nextL beforeR nextR checkedL checkedR notAdvance
      (\inputs => partialEffectMapForRespects ne ke (OInsert root Root comp) OInsertTag beforeL _ _ inputs))
    (orderedRootReplay ne ke tailL tailR)
  where
    0 notAdvance : (actor : name) -> Not (the (Action name key value world error) (OInsert root Root comp) = LAdvance actor)
    notAdvance actor Refl impossible
