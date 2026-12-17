module DGamma.R269ResidualSweep

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R266NativeAdvance
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import Decidable.Equality

import DGamma.R266ResidualEnd
import DGamma.R269AdvanceSweep
import DGamma.R269AppendSweep
import DGamma.R269Sweep
import DGamma.R269WalkAdmission

%default total
%unbound_implicits off

||| Compose the exact R266 residual history. At a local refusal, the
||| tape before that refusal is the endpoint and no new node is added.
public export
0 r269ResidualSweep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) -> R269WalkAdmission walk ->
  R269Sweep position (residualEndAt (r266ResidualEnd walk)) (residualHistory (r266ResidualEnd walk))
r269ResidualSweep (R266WidthDone _) _ = R269SweepDone
r269ResidualSweep (R266WidthStop _ _ _ _) _ = R269SweepDone
r269ResidualSweep (R266WidthMove sites head tag crossed later) (admitted, admissibleTail) =
  read (r266ResidualEnd later) Refl (r269ResidualSweep later admissibleTail)
  where
    0 read : (seen : R266ResidualTerminal (returnedRoot crossed)) -> (0 observed : r266ResidualEnd later = seen) ->
      R269Sweep (S position) (residualEndAt seen) (residualHistory seen) ->
      R269Sweep position (residualEndAt (r266ResidualEnd (R266WidthMove sites head tag crossed later)))
        (residualHistory (r266ResidualEnd (R266WidthMove sites head tag crossed later)))
    read (MkR266ResidualTerminal at ending history) observed checked = rewrite observed in
      r269AppendSweep (r269AdvanceSweep admitted) checked
