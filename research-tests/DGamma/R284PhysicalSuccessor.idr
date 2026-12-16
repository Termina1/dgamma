module DGamma.R284PhysicalSuccessor

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Inspect the actual suffix of a reached occurrence. At tape end give
||| the exact width; otherwise expose the next native edge at the very
||| next ordinal. This is not a search by action, tag, or actor.
public export
0 r284PhysicalSuccessor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  Either (S (locatedActionOrdinal hit) = transitionCount tape)
    (request : Action name key value world error ** next : LocatedActionOccurrence request tape **
      locatedActionOrdinal next = S (locatedActionOrdinal hit))
r284PhysicalSuccessor {name} {key} {world} {error} {value} {first} {final} {tape} hit =
  inspect (beforeActionOccurrence hit) (locatedTransition hit) (afterActionOccurrence hit)
    (actionOccurrenceDecomposition hit)
  where
    0 oneMore : {start, before, afterState : SystemState name key value world error} ->
      (early : Transitions start before) -> (edge : Transition before afterState) ->
      transitionCount (appendTransitions early (MoreTransitions edge NoTransitions)) = S (transitionCount early)
    oneMore NoTransitions _ = Refl
    oneMore (MoreTransitions _ rest) edge = cong S (oneMore rest edge)

    0 inspect : {before, afterState : SystemState name key value world error} ->
      (front : Transitions first before) -> (edge : Transition before afterState) ->
      (rest : Transitions afterState final) -> appendTransitions front (MoreTransitions edge rest) = tape ->
      Either (S (transitionCount front) = transitionCount tape)
        (request : Action name key value world error ** next : LocatedActionOccurrence request tape **
          locatedActionOrdinal next = S (transitionCount front))
    inspect front edge NoTransitions full = Left (trans (sym (oneMore front edge)) (cong transitionCount full))
    inspect front edge (MoreTransitions successor tail) full =
      (Right (transitionAction successor **
        MkLocatedActionOccurrence _ _ (appendTransitions front (MoreTransitions edge NoTransitions)) successor tail Refl
          (trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) (MoreTransitions successor tail)) full) **
        oneMore front edge))
