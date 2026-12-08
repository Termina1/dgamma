module DGamma.CP5O19StableOperationalSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native order syntax for one *selected* stable exchange. It deliberately
||| contains neither safety nor any operational result.
public export
record StableActorSwap (name : Type) (marked : name -> Bool) (source, goal : List name) where
  constructor MkStableActorSwap
  selectedOrderSwap : AdjacentActorOrderSwap name source goal
  0 selectedFree : Either (marked (actorLeft selectedOrderSwap) = False) (marked (actorRight selectedOrderSwap) = False)

export
nativeStableActorSwap : {name : Type} -> {marked : name -> Bool} -> {source, goal : List name} ->
  (step : StableExchange marked source goal) -> (0 unique : UniqueActors source) ->
  StableActorSwap name marked source goal
nativeStableActorSwap (ExchangeFree front left right back allowed) unique =
  MkStableActorSwap (MkAdjacentActorOrderSwap front left right back Refl Refl
    (uniqueAdjacentActors front left right back unique)) allowed
