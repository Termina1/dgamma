module DGamma.L2R72ReplayRootRetireSuffix

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Metatheory
import DGamma.L2R6Iteration
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R32NativeBarriers
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72ReplayableSuffix

%default total
%unbound_implicits off

||| Re-execute only the original suffix's own actions. A refusal or tag
||| mismatch reports the first failing suffix offset. Root provision-frame
||| equality follows from the two native insertion guards, not metadata.
export
replayRootRetireSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {oldStart, oldEnd : SystemState name key value world error} -> {oldRun : Transitions oldStart oldEnd} ->
  (suffix : ReplayableSuffix ne ke oldRun) -> (newStart : SystemState name key value world error) ->
  (0 valid : registryWellFormed @{ne} @{ke} newStart = True) ->
  Either Nat (ReachedSuffix ne ke oldRun newStart)
replayRootRetireSuffix ne ke (ReplaySuffixEnd old) new valid =
  Right (MkReachedSuffix new NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd old)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd new) SuffixFramesEnd Refl)
replayRootRetireSuffix ne ke (ReplaySuffixRoot before after {rest} root comp original remaining) new valid =
  case evaluateExpected ne ke (OInsert root Root comp) new OInsertTag of
    Left _ => Left 0
    Right (next ** checked) =>
      case replayRootRetireSuffix ne ke remaining next
        (checkedActionTargetValid ne ke (OInsert root Root comp) new next OInsertTag checked) of
        Left offset => Left (S offset)
        Right (MkReachedSuffix destination newRest leftTrail rightTrail frames word) =>
          Right (MkReachedSuffix destination
            (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) newRest)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep before
              (Fired ne ke (OInsert root Root comp) OInsertTag original) rest leftTrail)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep new
              (Fired ne ke (OInsert root Root comp) OInsertTag checked) newRest rightTrail)
            (SuffixFramesRoot root comp original checked valid
              (trans (fst (nativeProductionRootGuard ne ke root comp new next OInsertTag checked))
                (sym (fst (nativeProductionRootGuard ne ke root comp before after OInsertTag original)))) frames)
            (cong ((OInsert root Root comp) ::) word))
replayRootRetireSuffix ne ke (ReplaySuffixRetire before after {rest} actor original remaining) new valid =
  case evaluateExpected ne ke (ORetire actor) new ORetireTag of
    Left _ => Left 0
    Right (next ** checked) =>
      case replayRootRetireSuffix ne ke remaining next (checkedActionTargetValid ne ke (ORetire actor) new next ORetireTag checked) of
        Left offset => Left (S offset)
        Right (MkReachedSuffix destination newRest leftTrail rightTrail frames word) =>
          Right (MkReachedSuffix destination
            (MoreTransitions (Fired ne ke (ORetire actor) ORetireTag checked) newRest)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep before (Fired ne ke (ORetire actor) ORetireTag original) rest leftTrail)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep new (Fired ne ke (ORetire actor) ORetireTag checked) newRest rightTrail)
            (SuffixFramesRetire actor ORetireTag original checked valid frames) (cong ((ORetire actor) ::) word))
