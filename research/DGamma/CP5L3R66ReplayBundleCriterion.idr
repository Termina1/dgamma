module DGamma.CP5L3R66ReplayBundleCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R65OriginalEquivalence
import DGamma.CP5L3R66EndpointDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both bundles belong to the ORIGINAL tapes. Their fields are all the
||| execution premises R65 requires; no canonical or replayed comparison
||| enters this equivalence at the supplied tree and current map.
public export
0 l3r66ReplayBundleCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeL ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeR ->
  ( SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) ->
      L3R43PortableStaticDemand inputs
  , L3R43PortableStaticDemand inputs ->
      SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) )
l3r66ReplayBundleCriterion protocol inputs bundleL bundleR =
  ( l3r66EndpointDemand inputs (replayAligned bundleL) (replayAligned bundleR)
  , \demand => l3r65OriginalEquivalence inputs demand protocol
      (replayAligned bundleL) (replayAligned bundleR) (replayDiscipline bundleL) (replayDiscipline bundleR)
      (replayInitialWellFormed bundleL) (replayInitialEmpty bundleL)
      (replayQuiet bundleL) (replayQuiet bundleR) (replayNoFailure bundleL) (replayNoFailure bundleR)
      (replayTotal bundleL) (replayTotal bundleR) (replayIndependent bundleL) (replayIndependent bundleR) )
