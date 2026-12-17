module DGamma.R283WalkMeasuredRun

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281ReachedNextCells
import DGamma.R282OARequest
import Data.List
import Data.Nat
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.R239PhysicalTail
import DGamma.R259PhysicalWord
import DGamma.R281MapOriginalNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R281ReplayReachedOACell
import DGamma.R282OARequests
import DGamma.R282OAExecution
import DGamma.R283RetainRightSuffix
import DGamma.R283MovedControlSite
import Data.List.Quantifiers
import DGamma.R259ActivationKind
import DGamma.R283ReadMeasuredSlots
import DGamma.R283MeasuredRun

import Data.Maybe
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281ReachedLeftRefusal
import DGamma.R282SealedHop

import DGamma.R236ReselectionGeometry
import DGamma.R246TypedForwardReadback
import DGamma.R266EmbedOccurrence
import DGamma.R266SameOccurrenceCut
import DGamma.R267MapCell

%default total
%unbound_implicits off

||| Read a finite measured right-activation subword against the exact R282
||| execution. This is an overlay, not a rescheduler. Stop at mismatched
||| physical targets, exhausted requests, or the native refusal; recurse
||| only through the actual matching Right and its transported suffix.
public export
0 r283WalkMeasuredRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (natEq : DecEq Nat) ->
  {n, p : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> (run : R282OAExecution prior requests) ->
  {action : Action name key value world error} -> {tag : RuleTag} -> {word : List (Action name key value world error, RuleTag)} ->
  (control : R239MeasuredSite action tag p (cursorTrace prior)) ->
  (rightWord : R259PhysicalWord (cursorTrace prior) (S p) word) ->
  All (\label => R259ActivationKind (Builtin.fst label) (Builtin.snd label)) word ->
  R283MeasuredRun run control rightWord
r283WalkMeasuredRun {protocol} _ {prior} run control R259PhysicalNil _ = R283MeasuredDone {protocol} {prior} run control
r283WalkMeasuredRun {protocol} _ {prior} R282Finished control (R259PhysicalCons rightHead rightTail) _ =
  R283MeasuredOutOfRequests {protocol} {prior} control rightHead rightTail
r283WalkMeasuredRun {protocol} natEq {p} {prior} (R282Refused {request} {rest} images readOwn why actual)
    control (R259PhysicalCons rightHead rightTail) _ =
  case r283ReadMeasuredSlots natEq p (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) of
    Left miss => R283MeasuredRefusedMismatch {protocol} {prior} {request} {todo = rest} control rightHead rightTail images readOwn why actual miss
    Right (leftAt, rightAt) => R283MeasuredNeedsAuthority {protocol} {prior} {request} {todo = rest} control rightHead rightTail images readOwn why actual leftAt rightAt
r283WalkMeasuredRun {protocol} natEq {p} {prior} (R282Accepted {request} {rest} images readOwn step actual later)
    control (R259PhysicalCons rightHead rightTail) (_ :: tailGrammar) =
  case r283ReadMeasuredSlots natEq p (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) of
    Left miss => R283MeasuredAcceptedMismatch {protocol} {prior} {request} {todo = rest} {later} control rightHead rightTail images readOwn step actual miss
    Right (leftAt, rightAt) => R283MeasuredCross {protocol} {prior} {request} {todo = rest} {later} control rightHead rightTail images readOwn step actual leftAt rightAt
      (r283WalkMeasuredRun natEq {prior = nextCursor step} later (DPair.fst (r283MovedControlSite step control leftAt))
        (r283RetainRightSuffix step (replace {p = \site => LTE (S (S site)) (S (S p))} (sym leftAt) reflexive) rightTail) tailGrammar)
