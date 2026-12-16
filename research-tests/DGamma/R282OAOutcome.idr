module DGamma.R282OAOutcome

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282OARequest

%default total
%unbound_implicits off

||| The native R281 choice at the two actual images of this request.
||| Keep the branch payloads intact, rather than reducing refusal to a tag.
public export
0 R282OAOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  R281ReachedNextCells prior (originalRoute request) -> Type
R282OAOutcome {nameEq} {keyEq} {rightOwner} prior _ images =
  Either
    (R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
    (R281ReachedOASuccess prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
