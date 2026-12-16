module DGamma.CP5L3R66CapitalCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R66ReplayBundleCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the original bundles off the two actual capital values. The
||| criterion neither compares the sorted tapes nor requires any new
||| capital, derivation, or independent replay-equivalence premise.
public export
0 l3r66CapitalCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  IndependentCanonicalSchedule name key world error value protocol nameEq keyEq tapeL ->
  IndependentCanonicalSchedule name key world error value protocol nameEq keyEq tapeR ->
  ( SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) ->
      L3R43PortableStaticDemand inputs
  , L3R43PortableStaticDemand inputs ->
      SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) )
l3r66CapitalCriterion protocol inputs capitalL capitalR =
  l3r66ReplayBundleCriterion protocol inputs
    (chainReplayCapital (capitalPremises capitalL)) (chainReplayCapital (capitalPremises capitalR))
