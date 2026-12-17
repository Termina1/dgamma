module DGamma.R250DoneGeneratedReplayLaws

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The deletion and sorting Done constructors leave every actual birth
||| in place. Unlike the empty-domain R249 adapter, these laws preserve
||| arbitrary genuine generated births using the exact composed fold.
public export
0 r250DoneGeneratedReplayLaws :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (0 closingFree : NoClosingEpisodes name key world error value nameEq keyEq trace) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq (orderedSupportNames ordering) trace) ->
  (placement : CanonicalInputPlacement name key world error value nameEq keyEq final (orderedSupportNames ordering) trace trace) ->
  CanonicalReplayAccountingLaws name key world error value trace trace []
    (deletionSortingOccurrenceCorrespondence
      (r249ClosingFreeDone protocol nameEq keyEq trace premises closingFree) {ordering}
      (r249FixedOrderAlreadySorted protocol nameEq keyEq trace premises closingFree ordering blocks placement))
r250DoneGeneratedReplayLaws protocol nameEq keyEq trace premises closingFree ordering blocks placement =
  MkCanonicalReplayAccountingLaws (\birth => Right (birth ** Refl))
    (\left, right, same => same) (\stamp, withdrawn => absurd withdrawn)
