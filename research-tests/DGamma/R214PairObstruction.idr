module DGamma.R214PairObstruction

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19WholeRootObstructionSpike
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Conditional obstruction for the exact original order [4,0] -> [0,4],
||| not for arbitrary tails, a different fixture, or a proposed target trace.
public export
0 r214PairDeniesOperationalGivenIndependent :
  (independent : TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)) ->
  Not (OperationalAdjacentBlockSwap Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) r213PairDecomposition (r213PairBundleGivenIndependent independent)
    (r213PairSafetyGivenIndependent independent))
r214PairDeniesOperationalGivenIndependent independent actual =
  o19WholeNoTwoNonemptyForcedTails
    (blockSwapWholeDerivation actual) r213PairUnique
    (licensedTrace r213PairLeftCore) (licensedTrace r213PairLeftTail) Refl
    (snd r213PairLeftGrammar) (LTESucc LTEZero)
    (licensedTrace r213PairRightCore) (licensedTrace r213PairRightTail) Refl
    (snd r213PairRightGrammar) (LTESucc LTEZero)

||| Exact old CrossTrace caller telescope, taken as a function rather than
||| importing the broken module, and instantiated on the same native source.
public export
0 r214OldProducerDeniedGivenIndependent :
  (independent : TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)) ->
  Not ({name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (keyEq : DecEq key) ->
    (protocol : RegistrationProtocol key value world error) ->
    {sourceOrder, targetOrder : List name} ->
    (orderSwap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
    {initial, sourceFinal : SystemState name key value world error} ->
    (sourceTrace : Transitions initial sourceFinal) ->
    (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
      sourceOrder sourceTrace) ->
    (sourcePremises : ReplayInvariantBundle name key world error value protocol
      nameEq keyEq sourceTrace) ->
    (0 sourceUnique : UniqueRawNameInsertions name key world error value nameEq keyEq sourceTrace) ->
    (applicableSafety : AdjacentActorSwapSafety name key world error value protocol nameEq
      keyEq orderSwap sourceTrace sourceBlocks sourcePremises) ->
    OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq
      orderSwap sourceTrace sourceBlocks sourcePremises applicableSafety)
r214OldProducerDeniedGivenIndependent independent producer =
  r214PairDeniesOperationalGivenIndependent independent
    (producer (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
      r213PairSwap (licensedTrace r213PairPlan) r213PairDecomposition
      (r213PairBundleGivenIndependent independent) r213PairUnique (r213PairSafetyGivenIndependent independent))
