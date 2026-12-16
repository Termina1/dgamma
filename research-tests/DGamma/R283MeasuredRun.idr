module DGamma.R283MeasuredRun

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

import Data.Maybe
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281ReachedLeftRefusal
import DGamma.R282SealedHop

%default total
%unbound_implicits off

||| Structural overlay on the exact R282 run. Measure the same control and
||| the still-unconsumed right subword on the current tape. A native refusal
||| and a geometry mismatch are distinct, even if an off-route request
||| happens to succeed in the underlying R282 run. Only a matching native
||| Right can extend this overlay, on its literal returned cursor.
public export
data R283MeasuredRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
  {n : Nat} -> {requests : R282OARequests leftBlock rightBlock n} ->
  {word : List (Action name key value world error, RuleTag)} ->
  R282OAExecution prior requests -> R239MeasuredSite controlAction controlTag p (cursorTrace prior) ->
  R259PhysicalWord (cursorTrace prior) (S p) word -> Type where
  R283MeasuredDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
    {n : Nat} -> {requests : R282OARequests leftBlock rightBlock n} ->
    (run : R282OAExecution prior requests) ->
    (control : R239MeasuredSite controlAction controlTag p (cursorTrace prior)) ->
    R283MeasuredRun run control R259PhysicalNil
  R283MeasuredOutOfRequests :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
    {a : Action name key value world error} -> {tag : RuleTag} -> {tailWord : List (Action name key value world error, RuleTag)} ->
    (control : R239MeasuredSite controlAction controlTag p (cursorTrace prior)) ->
    (rightHead : R239MeasuredSite a tag (S p) (cursorTrace prior)) ->
    (rightTail : R259PhysicalWord (cursorTrace prior) (S (S p)) tailWord) ->
    R283MeasuredRun {protocol} {prior} (R282Finished {protocol} {prior} {leftBlock} {rightBlock}) control (R259PhysicalCons rightHead rightTail)
  R283MeasuredRefusedMismatch :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
    {n : Nat} -> {request : R282OARequest leftBlock rightBlock} -> {todo : R282OARequests leftBlock rightBlock n} ->
    {a : Action name key value world error} -> {tag : RuleTag} -> {tailWord : List (Action name key value world error, RuleTag)} ->
    (control : R239MeasuredSite controlAction controlTag p (cursorTrace prior)) ->
    (rightHead : R239MeasuredSite a tag (S p) (cursorTrace prior)) ->
    (rightTail : R259PhysicalWord (cursorTrace prior) (S (S p)) tailWord) ->
    (images : R281ReachedNextCells prior (originalRoute request)) ->
    (0 readOwn : r281MapOriginalNextCells prior (originalRoute request) = images) ->
    (why : R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 actual : r281ReplayReachedOACell prior (originalRoute request) images = Left why) ->
    (miss : Either (Not (locatedActionOrdinal (mappedHit (reachedLeft images)) = p))
      (locatedActionOrdinal (mappedHit (reachedLeft images)) = p, Not (locatedActionOrdinal (mappedHit (reachedRight images)) = S p))) ->
    R283MeasuredRun {protocol} {prior} (R282Refused {protocol} {prior} {request} {rest = todo} images readOwn why actual) control (R259PhysicalCons rightHead rightTail)
  R283MeasuredAcceptedMismatch :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
    {n : Nat} -> {request : R282OARequest leftBlock rightBlock} -> {todo : R282OARequests leftBlock rightBlock n} ->
    {a : Action name key value world error} -> {tag : RuleTag} -> {tailWord : List (Action name key value world error, RuleTag)} ->
    (control : R239MeasuredSite controlAction controlTag p (cursorTrace prior)) ->
    (rightHead : R239MeasuredSite a tag (S p) (cursorTrace prior)) ->
    (rightTail : R259PhysicalWord (cursorTrace prior) (S (S p)) tailWord) ->
    (images : R281ReachedNextCells prior (originalRoute request)) ->
    (0 readOwn : r281MapOriginalNextCells prior (originalRoute request) = images) ->
    (step : R281ReachedOASuccess prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 actual : r281ReplayReachedOACell prior (originalRoute request) images = Right step) ->
    {later : R282OAExecution (nextCursor step) todo} ->
    (miss : Either (Not (locatedActionOrdinal (mappedHit (reachedLeft images)) = p))
      (locatedActionOrdinal (mappedHit (reachedLeft images)) = p, Not (locatedActionOrdinal (mappedHit (reachedRight images)) = S p))) ->
    R283MeasuredRun {protocol} {prior} (R282Accepted {protocol} {prior} {request} {rest = todo} images readOwn step actual later) control (R259PhysicalCons rightHead rightTail)
  R283MeasuredNeedsAuthority :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
    {n : Nat} -> {request : R282OARequest leftBlock rightBlock} -> {todo : R282OARequests leftBlock rightBlock n} ->
    {a : Action name key value world error} -> {tag : RuleTag} -> {tailWord : List (Action name key value world error, RuleTag)} ->
    (control : R239MeasuredSite controlAction controlTag p (cursorTrace prior)) ->
    (rightHead : R239MeasuredSite a tag (S p) (cursorTrace prior)) ->
    (rightTail : R259PhysicalWord (cursorTrace prior) (S (S p)) tailWord) ->
    (images : R281ReachedNextCells prior (originalRoute request)) ->
    (0 readOwn : r281MapOriginalNextCells prior (originalRoute request) = images) ->
    (why : R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 actual : r281ReplayReachedOACell prior (originalRoute request) images = Left why) ->
    (0 leftAt : locatedActionOrdinal (mappedHit (reachedLeft images)) = p) ->
    (0 rightAt : locatedActionOrdinal (mappedHit (reachedRight images)) = S p) ->
    R283MeasuredRun {protocol} {prior} (R282Refused {protocol} {prior} {request} {rest = todo} images readOwn why actual) control (R259PhysicalCons rightHead rightTail)
  R283MeasuredCross :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {controlAction : Action name key value world error} -> {controlTag : RuleTag} -> {p : Nat} ->
    {n : Nat} -> {request : R282OARequest leftBlock rightBlock} -> {todo : R282OARequests leftBlock rightBlock n} ->
    {a : Action name key value world error} -> {tag : RuleTag} -> {tailWord : List (Action name key value world error, RuleTag)} ->
    (control : R239MeasuredSite controlAction controlTag p (cursorTrace prior)) ->
    (rightHead : R239MeasuredSite a tag (S p) (cursorTrace prior)) ->
    (rightTail : R259PhysicalWord (cursorTrace prior) (S (S p)) tailWord) ->
    (images : R281ReachedNextCells prior (originalRoute request)) ->
    (0 readOwn : r281MapOriginalNextCells prior (originalRoute request) = images) ->
    (step : R281ReachedOASuccess prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 actual : r281ReplayReachedOACell prior (originalRoute request) images = Right step) ->
    {later : R282OAExecution (nextCursor step) todo} ->
    (0 leftAt : locatedActionOrdinal (mappedHit (reachedLeft images)) = p) ->
    (0 rightAt : locatedActionOrdinal (mappedHit (reachedRight images)) = S p) ->
    R283MeasuredRun {protocol} {prior = nextCursor step} later (DPair.fst (r283MovedControlSite step control leftAt))
      (r283RetainRightSuffix step (replace {p = \site => LTE (S (S site)) (S (S p))} (sym leftAt) reflexive) rightTail) ->
    R283MeasuredRun {protocol} {prior} (R282Accepted {protocol} {prior} {request} {rest = todo} images readOwn step actual later) control (R259PhysicalCons rightHead rightTail)
