module DGamma.R284CertifiedOA

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory

%default total
%unbound_implicits off

||| Successful output of the new dispatcher: the history belongs to
||| this very returned cursor and this very carried singleton step.
public export
0 R284CertifiedOA :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftRequest, rightRequest : Action name key value world error} ->
  (left : LocatedActionOccurrence leftRequest (cursorTrace prior)) ->
  (right : LocatedActionOccurrence rightRequest (cursorTrace prior)) ->
  (rightOwner : name) -> Type
R284CertifiedOA prior left right rightOwner =
  (step : R281ReachedOASuccess prior left right rightOwner **
    R282HopHistory prior (nextCursor step) (nextNodeStep step) (locatedActionOrdinal left))
