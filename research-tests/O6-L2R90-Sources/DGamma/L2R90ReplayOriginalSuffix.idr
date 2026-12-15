module DGamma.L2R90ReplayOriginalSuffix

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72ReplayableSuffix
import DGamma.L2R90RunSuffixRetire
import DGamma.L2R90RunSuffixRoot

%default total
%unbound_implicits off

||| Induct over the original Root/Retire grammar alone. At each actual
||| successor, preserve ordered snapshot agreement and bilateral validity.
||| The paired suffix frames are results of this induction, not inputs.
export
replayOriginalSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {oldStart, oldEnd : SystemState name key value world error} -> {oldRun : Transitions oldStart oldEnd} ->
  (suffix : ReplayableSuffix ne ke oldRun) -> (newStart : SystemState name key value world error) ->
  (0 same : runtimeSnapshot oldStart = runtimeSnapshot newStart) ->
  (0 oldValid : registryWellFormed @{ne} @{ke} oldStart = True) ->
  (0 newValid : registryWellFormed @{ne} @{ke} newStart = True) ->
  Subset (ReachedSuffix ne ke oldRun newStart) (\reached =>
    (runtimeSnapshot oldEnd = runtimeSnapshot (suffixEnd reached),
     registryWellFormed @{ne} @{ke} oldEnd = True,
     registryWellFormed @{ne} @{ke} (suffixEnd reached) = True))
replayOriginalSuffix ne ke (ReplaySuffixEnd old) new same oldValid newValid = Element
  (MkReachedSuffix new NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd old)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd new) SuffixFramesEnd Refl)
  (same, oldValid, newValid)
replayOriginalSuffix {name} {key} {world} {error} {value} ne ke
    (ReplaySuffixRoot before after {rest} root comp original remaining) new same oldValid newValid =
  case runSuffixRoot ne ke root comp before after new original same newValid of
    Element next edge =>
      case replayOriginalSuffix ne ke remaining next (snd edge)
          (checkedActionTargetValid ne ke (OInsert root Root comp) before after OInsertTag original)
          (checkedActionTargetValid ne ke (OInsert root Root comp) new next OInsertTag (fst edge)) of
        Element (MkReachedSuffix destination newRest leftTrail rightTrail frames word) certificate =>
          Element (MkReachedSuffix destination
            (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (fst edge)) newRest)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep before
              (Fired ne ke (OInsert root Root comp) OInsertTag original) rest leftTrail)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep new
              (Fired ne ke (OInsert root Root comp) OInsertTag (fst edge)) newRest rightTrail)
            (SuffixFramesRoot root comp original (fst edge) newValid
              (sym (cong (provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
                (componentProvisions comp)) (cong snapshotBindings same))) frames)
            (cong ((OInsert root Root comp) ::) word)) certificate
replayOriginalSuffix ne ke (ReplaySuffixRetire before after {rest} actor original remaining) new same oldValid newValid =
  case runSuffixRetire ne ke actor before after new original same newValid of
    Element next edge =>
      case replayOriginalSuffix ne ke remaining next (snd edge)
          (checkedActionTargetValid ne ke (ORetire actor) before after ORetireTag original)
          (checkedActionTargetValid ne ke (ORetire actor) new next ORetireTag (fst edge)) of
        Element (MkReachedSuffix destination newRest leftTrail rightTrail frames word) certificate =>
          Element (MkReachedSuffix destination
            (MoreTransitions (Fired ne ke (ORetire actor) ORetireTag (fst edge)) newRest)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep before
              (Fired ne ke (ORetire actor) ORetireTag original) rest leftTrail)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep new
              (Fired ne ke (ORetire actor) ORetireTag (fst edge)) newRest rightTrail)
            (SuffixFramesRetire actor ORetireTag original (fst edge) newValid frames)
            (cong ((ORetire actor) ::) word)) certificate
