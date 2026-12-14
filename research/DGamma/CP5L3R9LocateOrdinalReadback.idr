module DGamma.CP5L3R9LocateOrdinalReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Reify a native ordinal readback into the dependent split at that ordinal.
export
0 l3r9LocateOrdinalReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) -> (ordinal : Nat) ->
  (action : Action name key value world error) ->
  (0 readback : rawClosingActionAt name key world error value ordinal tape = Just action) ->
  (occurrence : LocatedActionOccurrence action tape ** locatedActionOrdinal occurrence = ordinal)
l3r9LocateOrdinalReadback NoTransitions ordinal action readback = case readback of Refl impossible
l3r9LocateOrdinalReadback {initial} (MoreTransitions (Fired {afterState} stepNameEq stepKeyEq observed tag checked) rest) Z action readback =
  (MkLocatedActionOccurrence initial afterState NoTransitions (Fired stepNameEq stepKeyEq observed tag checked) rest
    (justInjective readback) Refl ** Refl)
l3r9LocateOrdinalReadback {name} {key} {world} {error} {value}
  (MoreTransitions step rest) (S ordinal) action readback =
  case l3r9LocateOrdinalReadback rest ordinal action readback of
    (occurrence ** exact) =>
      (currentBirthPrependLocation name key world error value step rest action occurrence **
        trans (currentBirthPrependOrdinal name key world error value step rest action occurrence) (cong S exact))
