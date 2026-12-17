module DGamma.R278PreControlBirth

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R278SourceSplitAtBodyCut

%default total
%unbound_implicits off

||| Use the checked control's own lookup to read its exact child birth in
||| the strict pre-control prefix. Parent and component come from the row.
public export
0 r278PreControlBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  {owner, controlled : name} -> (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (edge : Transition before afterState) -> (earlier : Transitions (blockStart block) before) ->
  (later : Transitions afterState (blockEnd block)) ->
  appendTransitions earlier (MoreTransitions edge later) = blockBody block ->
  {action : Action name key value world error} -> {control : O19LocalControl controlled action} ->
  (row : R264ControlRow nameEq keyEq (ChildOf owner) controlled control edge) ->
  LocatedActionOccurrence (OInsert controlled (ChildOf owner) (fiberComponent (controlFiber row)))
    (appendTransitions (prefixToBlockOpening block) earlier)
r278PreControlBirth {name} {key} {world} {error} {value} nameEq keyEq protocol source bundle {owner} {controlled}
    block edge earlier later same row =
  replace {p = \parent => LocatedActionOccurrence (OInsert controlled parent (fiberComponent (controlFiber row))) prior}
    (controlParent row)
    (rawMetadataBirthAtPrefix name key world error value nameEq keyEq prior prior NoTransitions
      (currentBirthTraceAppendEmpty name key world error value prior) prefixAligned
      (replayInitialEmpty bundle) controlled (controlFiber row) (controlLookup row))
  where
    0 prior : Transitions first before
    prior = appendTransitions (prefixToBlockOpening block) earlier
    0 prefixAligned : AlignedTransitions name key world error value nameEq keyEq prior
    prefixAligned = fst (alignedAppendSplit prior (MoreTransitions edge (appendTransitions later (traceAfterBlock block)))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (r278SourceSplitAtBodyCut block edge earlier later same)) (replayAligned bundle)))
