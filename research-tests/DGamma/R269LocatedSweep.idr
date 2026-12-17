module DGamma.R269LocatedSweep

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R266OpeningHistory
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R269AppendSweep
import DGamma.R269OpeningSweep
import DGamma.R269ResidualSweep
import DGamma.R269Sweep
import DGamma.R269WalkAdmission

%default total
%unbound_implicits off

||| The exact composed history used by both the R266 release and R267
||| mapped cells. The retreat/stop channel cannot advance this endpoint.
public export
0 r269LocatedSweep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel, width : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval word run) -> {core : Transitions start bound} ->
  (walk : R266ResidualPrefix (targetRootCursor interval) owner core width) -> R269WalkAdmission walk ->
  R269Sweep position (residualEndAt (r266ResidualEnd walk))
    (o19AppendFinite (r266OpeningHistory (targetTerminal interval)) (residualHistory (r266ResidualEnd walk)))
r269LocatedSweep interval walk admission = r269AppendSweep (r269OpeningSweep (targetTerminal interval))
  (r269ResidualSweep walk admission)
