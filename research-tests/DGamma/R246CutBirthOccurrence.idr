module DGamma.R246CutBirthOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the birth of the observed row from the actual aligned native
||| prefix of an occurrence. Its parent and component come from that row,
||| not from a guessed target component or a current-name renaming.
public export
0 r246CutBirthOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tape ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry (actionBeforeState hit)) = Just fiber ->
  LocatedActionOccurrence (OInsert selected (fiberParent fiber) (fiberComponent fiber)) tape
r246CutBirthOccurrence {name} {key} {world} {error} {value} protocol nameEq keyEq {tape} bundle hit selected fiber found =
  rawMetadataBirthAtPrefix name key world error value nameEq keyEq tape
    (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) (actionOccurrenceDecomposition hit)
    (fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (actionOccurrenceDecomposition hit)) (replayAligned bundle))))
    (replayInitialEmpty bundle) selected fiber found
