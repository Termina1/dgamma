module DGamma.R284AcceptedSites

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOASuccess

import DGamma.R282OARequests

import DGamma.R284OAExecution

%default total
%unbound_implicits off

||| The physical cuts of the actual successful nodes, in execution order.
public export
0 r284AcceptedSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> R284OAExecution prior requests -> List Nat
r284AcceptedSites {prior} R284Finished = []
r284AcceptedSites {prior} (R284Refused _ _ _ _) = []
r284AcceptedSites (R284Accepted images _ _ _ later) = locatedActionOrdinal (mappedHit (reachedLeft images)) :: r284AcceptedSites later
