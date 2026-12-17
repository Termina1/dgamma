module DGamma.R249NativeCanonicalDone

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R249ClosingFreeDone
import DGamma.R249EmptyGeneratedReplayLaws
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce canonical capital in the terminal case from native evidence.
||| No reduction, sorting result, canonical trace, or accounting value is
||| passed in. Both exact Done derivations are assembled at the native tape.
public export
0 r249NativeCanonicalDone :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (0 closingFree : NoClosingEpisodes name key world error value nameEq keyEq trace) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq (orderedSupportNames ordering) trace) ->
  (placement : CanonicalInputPlacement name key world error value nameEq keyEq final (orderedSupportNames ordering) trace trace) ->
  ({child, parent : name} -> {component : Component key value world error} -> LocatedGeneratedRegistration child parent component trace -> Void) ->
  IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace
r249NativeCanonicalDone protocol nameEq keyEq {final} trace premises closingFree ordering blocks placement absent =
  assembleIndependentCanonicalSchedule nameEq keyEq protocol trace (MkCanonicalizationPremises premises)
    (r249ClosingFreeDone protocol nameEq keyEq trace premises closingFree) ordering
    (r249FixedOrderAlreadySorted protocol nameEq keyEq trace premises closingFree ordering blocks placement)
    (MkCanonicalSupportTransport (\actor => Refl) (orderedSupportLinearization ordering) (\canonical, samePlacement => samePlacement))
    (assembleOneTraceAccountingFromReplay
      (r249ClosingFreeDone protocol nameEq keyEq trace premises closingFree) ordering
      (r249FixedOrderAlreadySorted protocol nameEq keyEq trace premises closingFree ordering blocks placement)
      (r249IdentityCanonicalEndpoint nameEq keyEq final) Refl (sameExternalOrchestrationReflexiveSpike nameEq trace)
      (r249EmptyGeneratedReplayLaws absent))
    (\generation, withdrawn => absurd withdrawn)
