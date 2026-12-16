module DGamma.R278AliasedRetireImpossible

import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R264ControlRow
import DGamma.R278SourceSplitAtBodyCut
import DGamma.R278ControlNoReinsert
import DGamma.R278CheckedRetireKeepsRow
import DGamma.R278QuietBlockFinalClean

%default total
%unbound_implicits off

||| Exclude an actual right Retire alias using ORIGINAL quiet at the final
||| cut. Clean presence frames backwards through the exact birth-free suffix,
||| contradicting the true retirement bit immediately after this checked edge.
public export
0 r278AliasedRetireImpossible :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (edge : Transition before afterState) ->
  (earlier : Transitions (blockStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) before) ->
  (later : Transitions afterState (blockEnd (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  appendTransitions earlier (MoreTransitions edge later) = blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  {controlled : name} ->
  R264ControlRow nameEq keyEq (ChildOf (actorRight swap)) controlled LocalRetire edge -> controlled = actorLeft swap -> Void
r278AliasedRetireImpossible nameEq keyEq protocol swap source blocks bundle safety unique edge earlier later same {controlled} row alias =
  case r278QuietBlockFinalClean nameEq keyEq (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (replayQuiet bundle) of
    (finalRow ** (found, clean)) => case o19CleanBeforeNoBirthSpine nameEq keyEq controlled suffix aligned
        (r278ControlNoReinsert nameEq keyEq protocol source bundle unique prior edge suffix split row) finalRow
        (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last)) alias) found) clean of
      (afterRow ** (postFound, postClean)) =>
        uninhabited (trans (sym (retireSets (controlFiber row)))
          (trans (cong retired (justInjective (trans (sym (fst (r278CheckedRetireKeepsRow nameEq row))) postFound))) postClean))
  where
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 prior : Transitions first before
    prior = appendTransitions (prefixToBlockOpening rightBlock) earlier
    0 suffix : Transitions afterState last
    suffix = appendTransitions later (traceAfterBlock rightBlock)
    0 split : appendTransitions prior (MoreTransitions edge suffix) = source
    split = r278SourceSplitAtBodyCut rightBlock edge earlier later same
    0 aligned : AlignedTransitions name key world error value nameEq keyEq suffix
    aligned = snd (alignedAppendSplit (MoreTransitions edge NoTransitions) suffix
      (snd (alignedAppendSplit prior (MoreTransitions edge suffix)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) (replayAligned bundle)))))
    0 retireSets : (fiber : Fiber name key value world error) -> retired (retireFiber fiber) = True
    retireSets (MkFiber component parent retiredFlag table life) = Refl
