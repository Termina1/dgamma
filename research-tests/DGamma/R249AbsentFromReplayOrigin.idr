module DGamma.R249AbsentFromReplayOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RawClosingRankSpike

%default total
%unbound_implicits off

||| The selected occurrence map traces a target action to a genuine original
||| occurrence of that exact action. Its original coordinate need not agree.
public export
0 r249AbsentFromReplayOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> {target : Transitions initial targetFinal} ->
  (origins : ActionRegistrationReplayCorrespondence name key world error value source target) ->
  (action : Action name key value world error) ->
  ((ordinal : Nat) -> rawClosingActionAt name key world error value ordinal source = Just action -> Void) ->
  LocatedActionOccurrence action target -> Void
r249AbsentFromReplayOrigin {name} {key} {world} {error} {value} source origins action absent hit =
  reject (replayActionOrigin origins hit)
  where
    0 reject : (origin : LocatedActionOccurrence action source) -> Void
    reject origin = absent (locatedActionOrdinal origin)
      (rawClosingActionAtLocated name key world error value source action origin)
