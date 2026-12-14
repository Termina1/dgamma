module DGamma.CP5L3R10DecideEpisodeRole

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationFilter
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Decider at a single proposed role. Separate the selected lifecycle case
||| from the already available exact registered-generation test so both
||| witnesses reduce at observed-value boundaries.
public export
0 l3r10DecideEpisodeRole :
  (nameEq : DecEq Nat) -> (selected : Nat) -> (registered : List (RegistrationGeneration Nat)) ->
  (site : Nat) -> (live : GenerationEnvironment Nat) -> (action : Action Nat Void (const Unit) Unit Void) ->
  Dec (EpisodeGenerationDeletedActor nameEq selected registered site live action)
l3r10DecideEpisodeRole nameEq selected registered site live action =
  case decEq @{nameEq} (actionOwner action) selected of
    No foreignOwner => case decGenerationOwnedActor nameEq registered site live action of
      Yes owned => Yes (DeleteRegisteredGeneration owned)
      No outside => No (rejectOwner foreignOwner outside)
    Yes actor => case decEq (isLifecycleAction action) True of
      Yes lifecycle => Yes (DeleteEpisodeGenerationLifecycle actor lifecycle)
      No orchestration => case decGenerationOwnedActor nameEq registered site live action of
        Yes owned => Yes (DeleteRegisteredGeneration owned)
        No outside => No (rejectOrchestration orchestration outside)
  where
    0 rejectOwner : Not (actionOwner action = selected) ->
      Not (GenerationOwnedActor nameEq registered site live action) ->
      Not (EpisodeGenerationDeletedActor nameEq selected registered site live action)
    rejectOwner foreignOwner outside (DeleteEpisodeGenerationLifecycle owner lifecycle) = foreignOwner owner
    rejectOwner foreignOwner outside (DeleteRegisteredGeneration owned) = outside owned

    0 rejectOrchestration : Not (isLifecycleAction action = True) ->
      Not (GenerationOwnedActor nameEq registered site live action) ->
      Not (EpisodeGenerationDeletedActor nameEq selected registered site live action)
    rejectOrchestration orchestration outside (DeleteEpisodeGenerationLifecycle owner lifecycle) = orchestration lifecycle
    rejectOrchestration orchestration outside (DeleteRegisteredGeneration owned) = outside owned
