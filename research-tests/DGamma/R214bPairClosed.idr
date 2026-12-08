module DGamma.R214bPairClosed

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
import DGamma.R214PairRuntime
import DGamma.R214PairObstruction
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| All original invariant fields, on the one native licensed source.
public export
0 r214bPairBundle :
  ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
r214bPairBundle = r213PairBundleGivenIndependent r214PairIndependent

||| Original safety, with no pending independence or other premise.
public export
0 r214bPairSafety :
  AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) r213PairDecomposition r214bPairBundle
r214bPairSafety = r213PairSafetyGivenIndependent r214PairIndependent

||| No operational result on this exact source, decomposition, bundle and safety.
public export
0 r214bPairDeniesOperational :
  Not (OperationalAdjacentBlockSwap Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) r213PairDecomposition r214bPairBundle r214bPairSafety)
r214bPairDeniesOperational = r214PairDeniesOperationalGivenIndependent r214PairIndependent

||| Refutes the old polymorphic producer type, not Theorem 73.
public export
0 r214bOldProducerDenied :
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
r214bOldProducerDenied = r214OldProducerDeniedGivenIndependent r214PairIndependent
