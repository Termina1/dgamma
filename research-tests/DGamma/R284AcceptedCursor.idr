module DGamma.R284AcceptedCursor

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOASuccess
import DGamma.R282OARequest
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284AcceptedRequest

%default total
%unbound_implicits off

||| Project the exact accepted cursor; never rebuild a tape or a history.
public export
0 r284AcceptedCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {request : R282OARequest leftBlock rightBlock} -> R284AcceptedRequest prior request ->
  O19ReachedCursor name key world error value protocol nameEq keyEq source
r284AcceptedCursor accepted = nextCursor (DPair.fst (DPair.fst (DPair.snd accepted)))
