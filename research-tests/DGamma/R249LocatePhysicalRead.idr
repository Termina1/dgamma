module DGamma.R249LocatePhysicalRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Reify a successful read at its exact index, including its genuine
||| before/after states, edge and decomposition. No unchecked `ActionOccurs`.
public export
0 r249LocatePhysicalRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (trace : Transitions initial final) -> (ordinal : Nat) -> (action : Action name key value world error) ->
  rawClosingActionAt name key world error value ordinal trace = Just action ->
  (hit : LocatedActionOccurrence action trace ** locatedActionOrdinal hit = ordinal)
r249LocatePhysicalRead NoTransitions ordinal action read = case read of Refl impossible
r249LocatePhysicalRead (MoreTransitions (Fired nameEq keyEq request tag checked) rest) Z action read =
  (MkLocatedActionOccurrence _ _ NoTransitions (Fired nameEq keyEq request tag checked) rest (justInjective read) Refl ** Refl)
r249LocatePhysicalRead (MoreTransitions edge rest) (S ordinal) action read =
  case r249LocatePhysicalRead rest ordinal action read of
    (MkLocatedActionOccurrence source target prior fired suffix exact split ** at) =>
      (MkLocatedActionOccurrence source target (MoreTransitions edge prior) fired suffix exact
        (cong (MoreTransitions edge) split) ** cong S at)
