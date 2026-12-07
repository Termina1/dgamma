module DGamma.L2R22PhaseResult

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R21Episode
import DGamma.L2R21Group
import DGamma.L2R21GroupTerminal
import DGamma.L2R22GroupMoves
import DGamma.L2R22GroupFront
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce the EXISTING PhaseIterationResult, not a weaker synonym. The
||| prefix is the actual release-complete owned interval. Front/no-retire
||| and the full structural phase family are outputs, not caller premises.
export
0 measuredGroupPhaseResult : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n : Nat} ->
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {oldTrace : Transitions initial oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp n base firstCheck start) ->
  (0 measured : GroupDistanceIteration name key world error value nameEq keyEq seed later owner firstComp nextComp n normal) ->
  PhaseIterationResult name key world error value nameEq keyEq start
measuredGroupPhaseResult {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {afterFirst} {pre}
  base ready skipNext {firstCheck} normal measured =
  MkPhaseIterationResult (groupEnd normal)
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (groupSecondCheck normal)) (groupSuffix normal))))
    (normalizedGroupTrail normal) (measuredIteration measured) (snd (snd (terminalDistances measured)))
    (iterationEndpoint (measuredIteration measured))
    (MkFrontNormal True (cong fst frontBits) Refl) (MkForcedRootNeverRetired True (cong snd frontBits) Refl)
    (\item, member, forced => snd (retirePathTerminalFacts (groupPath normal)) item member forced)
  where
    0 frontBits : scanFrontDisposition nameEq keyEq (normalizedGroupTrail normal) 0 False (normalizedGroupTrail normal) = (True, True)
    frontBits = nativeTerminalFrontBits {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base ready skipNext firstCheck
      (groupSecondCheck normal) (groupSuffixRun normal)

||| Bundle and old result on exactly one terminal trail. The source really
||| contains the release core (no source bundle). The terminal claims actual
||| ordered placement, not an inference from saturating distance zero.
export
0 measuredPlacedPhaseResult : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n : Nat} ->
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error} -> {oldTrace : Transitions initial oldEnd} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq owner firstComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace source)) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp n base firstCheck start) ->
  (0 measured : GroupDistanceIteration name key world error value nameEq keyEq seed later owner firstComp nextComp n normal) ->
  (0 originalActive : supportedActiveAt @{nameEq} owner oldEnd = True) ->
  (phase : PhaseIterationResult name key world error value nameEq keyEq start **
    PlacedBundle name key world error value nameEq keyEq (iterationTrail phase) (transitionCount (episodePrefixTrace source)))
measuredPlacedPhaseResult source base ready skipNext normal measured originalActive =
  (measuredGroupPhaseResult base ready skipNext normal measured **
   groupTerminalPlaced source ready skipNext normal originalActive)

||| Map the old coordinate distances over the actual terminal catalog. Work
||| with the observed normal rather than reducing a closed normalization.
export
0 measuredGroupEndCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n : Nat} ->
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {oldTrace : Transitions initial oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp n base firstCheck start) ->
  (0 measured : GroupDistanceIteration name key world error value nameEq keyEq seed later owner firstComp nextComp n normal) ->
  map (\entry => rootDistance nameEq keyEq (normalizedGroupTrail normal) (catalogOrdinal entry))
    (scanRootCatalog 0 (normalizedGroupTrail normal)) = [0, 0]
measuredGroupEndCoordinates {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {afterFirst} {pre}
  base ready skipNext {firstCheck} normal measured =
  trans (cong (map (\entry => rootDistance nameEq keyEq (normalizedGroupTrail normal) (catalogOrdinal entry)))
    (groupCatalog (groupForcingFromRelease base ready skipNext firstCheck (RetireEmpty afterFirst) (groupSecondCheck normal) (groupSuffixRun normal))))
    (cong2 (::) (fst (terminalDistances measured)) (cong (:: []) (fst (snd (terminalDistances measured)))))
