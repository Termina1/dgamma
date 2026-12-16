module DGamma.CP5L3R54AppendHopEmbedding

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace

%default total
%unbound_implicits off

||| Move one physical transition from the unconsumed suffix to the end of
||| the installed body, preserving the original occurrence map verbatim.
public export
0 l3r54AppendHopEmbedding :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, start, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (prior : Transitions start before) -> (hop : Transition before afterState) ->
  (rest : Transitions afterState last) ->
  OccurrenceEmbedding (appendTransitions prior (MoreTransitions hop rest)) whole ->
  OccurrenceEmbedding (appendTransitions (appendTransitions prior (MoreTransitions hop NoTransitions)) rest) whole
l3r54AppendHopEmbedding {whole} prior hop rest embedded =
  replace {p = \tape => OccurrenceEmbedding tape whole}
    (sym (appendTransitionsAssociative prior (MoreTransitions hop NoTransitions) rest)) embedded
