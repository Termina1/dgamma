module DGamma.R243ReachedActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import Decidable.Equality

%default total
%unbound_implicits off

||| Final activity comes from the original final state through both actual
||| swaps, by the control quotient, not by equality of the endpoints.
public export
0 r243ReachedActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  supportedActiveAt @{nameEq} actor final = True ->
  supportedActiveAt @{nameEq} actor
    (replayedFinal (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))) = True
r243ReachedActive {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input
    {final} tail premises empty active =
  transport (o19FiniteEndpoint nameEq keyEq
    (r240TwoFinite protocol nameEq keyEq owner actor root component input tail premises empty)
    (replayFinalWellFormed premises)) active
  where
    0 transport : {reached : SystemState name key value world error} ->
      RelationalReplayEndpoint name key world error value nameEq keyEq final reached ->
      supportedActiveAt @{nameEq} actor final = True -> supportedActiveAt @{nameEq} actor reached = True
    transport {reached} endpoint sourceActive =
      trans (sym (o19SupportedActiveObserved nameEq actor final reached
        (lookupFiber @{nameEq} actor (registry final)) (lookupFiber @{nameEq} actor (registry reached)) Refl Refl
        (controlPointwise (replayedControls endpoint) actor))) sourceActive
