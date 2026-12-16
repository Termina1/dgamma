module DGamma.R284RequestOutcome

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R282OARequest

%default total
%unbound_implicits off

||| The certified native choice at the two actual images of this request.
||| Keep the branch payloads intact, rather than reducing refusal to a tag.
public export
0 R284RequestOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  R281ReachedNextCells prior (originalRoute request) -> Type
R284RequestOutcome {nameEq} {keyEq} {rightOwner} prior _ images =
  Either
    (R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
    (R284CertifiedOA prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
