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
