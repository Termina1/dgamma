module DGamma.L2R51LeafLifeReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R35LeafSuffix
import DGamma.L2R51EmptyFinish

%default total
%unbound_implicits off

||| Follow both actual Begin checks, and observe their own reloading
||| cells before pairing the actual Finish generators. The only cell
||| premise is the fresh empty-program component at each original opening.
export
0 singletonLeafLifeReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  {0 left, right, endL, endR : SystemState name key value world error} ->
  (original : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] left endL) ->
  (returned : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] right endR) ->
  (0 beforeL : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry left) = Just (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)) ->
  (0 beforeR : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry right) = Just (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)) ->
  RelationalReplayCorrespondence name key world error value (leafLifeTrace ne ke original) (leafLifeTrace ne ke returned)
singletonLeafLifeReplay {name} {key} {world} {error} {value} ne ke actor parent provisions {left} {right} {endL} {endR}
    (LeafLifeThen {opened = openL} _ beginL finishL LeafLifeDone)
    (LeafLifeThen {opened = openR} _ beginR finishR LeafLifeDone) beforeL beforeR =
  consRelationalReplayCorrespondence
    (Fired {before = left} {afterState = openL} ne ke (LBegin actor) LBeginTag beginL)
    (Fired {before = right} {afterState = openR} ne ke (LBegin actor) LBeginTag beginR)
    (MoreTransitions (Fired {before = openL} {afterState = endL} ne ke (LAdvance actor) LFinishTag finishL) NoTransitions)
    (MoreTransitions (Fired {before = openR} {afterState = endR} ne ke (LAdvance actor) LFinishTag finishR) NoTransitions)
    (singletonNonAdvanceRAR ne ke (LBegin actor) LBeginTag left openL right openR beginL beginR notAdvance (\inputs => PartialDefined inputs))
    (emptyFinishReplay ne ke actor parent provisions openL endL openR endR finishL finishR
      (emptyLeafOpeningLookup ne ke actor parent provisions left beforeL (MkCheckedEarlyApplication openL beginL))
      (emptyLeafOpeningLookup ne ke actor parent provisions right beforeR (MkCheckedEarlyApplication openR beginR)))
  where
    0 notAdvance : (n : name) -> Not (the (Action name key value world error) (LBegin actor) = LAdvance n)
    notAdvance n Refl impossible
