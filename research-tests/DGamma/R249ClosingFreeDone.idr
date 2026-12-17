module DGamma.R249ClosingFreeDone

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R249IdentityCanonicalEndpoint
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine zero-deletion reduction: the caller must rule out every closed
||| episode on THIS tape. Identity replay and empty withdrawal are explicit.
public export
0 r249ClosingFreeDone :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace ->
  NoClosingEpisodes name key world error value nameEq keyEq trace ->
  ClosingFreeReduction name key world error value protocol nameEq keyEq trace
r249ClosingFreeDone protocol nameEq keyEq {final} trace premises closed =
  MkClosingFreeReduction final trace (MkCanonicalizationPremises premises) closed
    (sameExternalOrchestrationReflexiveSpike nameEq trace) (identityRelationalReplayCorrespondence trace)
    (ClosingFreeDeletionDone trace) [] (r249IdentityCanonicalEndpoint nameEq keyEq final) Refl
    (MkCanonicalRegistrationCorrespondence id (\birth => Right (birth ** Refl))
      (\first, second, equal => equal) (\generation, member => absurd member))
