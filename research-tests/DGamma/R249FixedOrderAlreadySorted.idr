module DGamma.R249FixedOrderAlreadySorted

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R249IdentityCanonicalEndpoint
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Fixed-order sorting's terminal case on a genuinely reached tape. The
||| native blocks must already be ordered in the chosen support linearization,
||| cover its lifecycle work, and carry actual input placement for that tape.
public export
0 r249FixedOrderAlreadySorted :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (0 closingFree : NoClosingEpisodes name key world error value nameEq keyEq trace) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq final) ->
  ActorBlockDecomposition name key world error value nameEq keyEq (orderedSupportNames ordering) trace ->
  CanonicalInputPlacement name key world error value nameEq keyEq final (orderedSupportNames ordering) trace trace ->
  SortedClosingFreeTrace name key world error value protocol nameEq keyEq trace ordering
r249FixedOrderAlreadySorted protocol nameEq keyEq {final} trace premises closingFree ordering blocks placement =
  MkSortedClosingFreeTrace final trace
    (identityRelationalReplayCorrespondence trace) FiniteAdjacentSwapDone premises
    (sameExternalOrchestrationReflexiveSpike nameEq trace)
    (decomposedBlock blocks) (decomposedBlocksFollowOrder blocks)
    (decomposedOrderedBlockRangesDisjoint blocks) (decomposedLifecycleCoverage blocks)
    placement (r249IdentityCanonicalEndpoint nameEq keyEq final) Refl Refl
    (MkCanonicalRegistrationCorrespondence id (\birth => Right (birth ** Refl))
      (\first, second, equal => equal) (\generation, member => absurd member))
