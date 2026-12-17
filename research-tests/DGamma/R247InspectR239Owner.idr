module DGamma.R247InspectR239Owner

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import DGamma.R247InspectOwnerCore
import DGamma.R247InspectLocatedBlock
import DGamma.R247OriginalOwnerSplit
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a complete original owner episode on the authenticated R239
||| tape. The native opening is extracted when it ends sourceEarlier; the
||| actual post-opening core, installedness, exterior and final activity
||| are checked. Any later root control lies outside this singleton body.
public export
0 r247InspectR239Owner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {end : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) end) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) ->
  Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (r240OriginalWithTail input tail))
r247InspectR239Owner {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises =
  case decEq (installedAt @{nameEq} owner (sourceFirst input)) False of
    No _ => Nothing
    Yes startsClosed => case decEq (installedAt @{nameEq} owner (sourceCoreFirst input)) True of
      No _ => Nothing
      Yes coreOpened => consume (extractLastOpening nameEq keyEq owner (sourceEarlier input) (sourceEarlierAligned input) startsClosed coreOpened)
  where
    0 joinAlignment : {a, b, c : SystemState name key value world error} ->
      (front : Transitions a b) -> (later : Transitions b c) ->
      AlignedTransitions name key world error value nameEq keyEq front ->
      AlignedTransitions name key world error value nameEq keyEq later ->
      AlignedTransitions name key world error value nameEq keyEq (appendTransitions front later)
    joinAlignment _ later AlignedEnd after = after
    joinAlignment _ later (AlignedStep action tag equation rest prior) after =
      AlignedStep action tag equation (appendTransitions rest later) (joinAlignment rest later prior after)

    0 consume : LastOpeningResult name key world error value nameEq keyEq owner (sourceEarlier input) ->
      Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (r240OriginalWithTail input tail))
    consume (MkLastOpeningResult pre _ earlier opening NoTransitions cut _) =
      case r247InspectOwnerCore nameEq owner (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) of
        Nothing => Nothing
        Just owned => r247InspectLocatedBlock nameEq keyEq owner earlier opening
          (appendTransitions (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) (MoreTransitions (r240SourceRoot input) NoTransitions))
          (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail))
          (r247OriginalOwnerSplit input earlier opening cut tail
            (originalDecomposition (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)))
          (joinAlignment (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))
            (MoreTransitions (r240SourceRoot input) NoTransitions) (sourceCoreAligned input)
            (AlignedStep (OInsert root Root component) OInsertTag (sourceRootChecked input) NoTransitions AlignedEnd))
          (ActorWithForcedRoots (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) owned
            (MoreTransitions (r240SourceRoot input) NoTransitions) (sourceForced input))
    consume (MkLastOpeningResult _ _ _ _ (MoreTransitions _ _) _ _) = Nothing
