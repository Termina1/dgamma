module DGamma.R240RootActivationPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4TerminalRecovery
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Restrict the original bundle to its two actual adjacent occurrences.
export
0 r240PairIndependent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (original : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (suffix : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right suffix)) = original ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  TraceIndependent name key world error value keyEq (MoreTransitions left (MoreTransitions right NoTransitions))
r240PairIndependent {name} {key} {world} {error} {value} original front left right suffix decomposition premises =
  traceIndependentUnderEmbedding
    (\edge, occurs => replace {p = OccursIn edge} decomposition
      (underFront front (MoreTransitions left (MoreTransitions right suffix)) edge
        (appendLeftOccurrenceEmbedding (MoreTransitions left (MoreTransitions right NoTransitions)) suffix edge occurs)))
    (replayIndependent premises)
  where
    0 underFront : {start, cut, end, before, afterState : SystemState name key value world error} ->
      (earlier : Transitions start cut) -> (rest : Transitions cut end) ->
      (step : Transition before afterState) -> OccursIn step rest ->
      OccursIn step (appendTransitions earlier rest)
    underFront NoTransitions rest step occurs = occurs
    underFront (MoreTransitions head tail) rest step occurs = OccursLater (underFront tail rest step occurs)

||| Align precisely the two physical cells, not a reconstruction of their actions.
export
0 r240PairAligned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (original : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (suffix : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right suffix)) = original ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions))
r240PairAligned {name} {key} {world} {error} {value} {nameEq} {keyEq} original front left right suffix decomposition premises =
  fst (alignedAppendSplit (MoreTransitions left (MoreTransitions right NoTransitions)) suffix
    (snd (alignedAppendSplit front (MoreTransitions left (MoreTransitions right suffix))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym decomposition) (replayAligned premises)))))

||| Keep the only external payload on this O/A pair, using the diamond's
||| actual moved edges. A lifecycle edge cannot be root orchestration.
export
0 r240RootPairExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (root : name) -> (component : Component key value world error) ->
  transitionAction left = OInsert root Root component ->
  isLifecycleAction (transitionAction right) = True ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  SameExternalOrchestration nameEq
    (MoreTransitions left (MoreTransitions right NoTransitions))
    (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
r240RootPairExternal {name} {key} {world} {error} {value} {nameEq} left right root component rootLabel life diamond =
  SkipRightInternal (movedRight diamond) _
    (internal (movedRight diamond) (trans (cong isLifecycleAction (movedRightAction diamond)) life))
    (MatchExternalInput (OInsert root Root component) left _ (RootInsertStep rootLabel)
      (movedLeft diamond) NoTransitions (RootInsertStep (trans (movedLeftAction diamond) rootLabel))
      rootLabel (trans (movedLeftAction diamond) rootLabel)
      (SkipLeftInternal right NoTransitions (internal right life) SameExternalOrchestrationEnd))
  where
    0 internal : {before, afterState : SystemState name key value world error} ->
      (edge : Transition before afterState) -> isLifecycleAction (transitionAction edge) = True ->
      RootOrchestrationStep nameEq edge -> Void
    internal edge active (RootInsertStep label) = case trans (sym (cong isLifecycleAction label)) active of Refl impossible
    internal edge active (RootRetireStep _ _ _ label) = case trans (sym (cong isLifecycleAction label)) active of Refl impossible
    internal edge active (RootRemoveStep _ _ _ label) = case trans (sym (cong isLifecycleAction label)) active of Refl impossible

||| Root licensing has no parent, and distinct owners exclude the child
||| collision. All independence and alignment come from the whole source.
export
0 r240RootOADiamond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final, earlyLast : SystemState name key value world error} ->
  (original : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (suffix : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right suffix)) = original ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  (root : name) -> (component : Component key value world error) ->
  transitionAction left = OInsert root Root component ->
  PaperActivationStep right -> Not (transitionActor right = root) ->
  (early : Transition first earlyLast) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions early NoTransitions) ->
  transitionAction early = transitionAction right -> transitionTag early = transitionTag right ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  LocalRelationalDiamond name key world error value nameEq keyEq left right
r240RootOADiamond {name} {key} {world} {error} {value} {nameEq} {keyEq}
    original front left right suffix decomposition premises root component rootLabel activation distinct early earlyAligned actionSame tagSame valid =
  orchestrationActivationDiamondSpike nameEq keyEq left right early
    (r240PairAligned original front left right suffix decomposition premises) earlyAligned actionSame tagSame
    (PaperInsertStep rootLabel) activation
    (\same => distinct (trans (sym same) (trans (o19TransitionActorOwner left) (cong actionOwner rootLabel))))
    (\child, parent, payload, inserted, same => distinct (trans same (cong actionOwner (trans (sym inserted) rootLabel))))
    parentExclusion valid
    (r240PairIndependent original front left right suffix decomposition premises)
  where
    toParent : Action name key value world error -> Maybe (Parent name)
    toParent (OInsert child parent payload) = Just parent
    toParent _ = Nothing

    0 parentExclusion : (child, parent : name) -> (payload : Component key value world error) ->
      transitionAction left = OInsert child (ChildOf parent) payload -> Not (transitionActor right = parent)
    parentExclusion child parent payload inserted _ =
      case cong toParent (trans (sym rootLabel) inserted) of Refl impossible
