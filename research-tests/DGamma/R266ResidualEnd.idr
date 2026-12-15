module DGamma.R266ResidualEnd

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

%default total
%unbound_implicits off

||| Compose only existing successful nodes. A local stop contributes no
||| node and leaves the cursor on the tape on which it was observed.
public export
0 r266ResidualEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> R266ResidualPrefix old owner core width -> R266ResidualTerminal old
r266ResidualEnd {position} {old} (R266WidthDone _) = MkR266ResidualTerminal position old FiniteAdjacentSwapDone
r266ResidualEnd {position} {old} (R266WidthStop _ _ _ _) = MkR266ResidualTerminal position old FiniteAdjacentSwapDone
r266ResidualEnd (R266WidthMove _ _ _ crossed later) = case r266ResidualEnd later of
  MkR266ResidualTerminal at ending history => MkR266ResidualTerminal at ending
    (o19AppendFinite (nonEmptyToFiniteAdjacentSwapDerivation (oneExtension crossed)) history)
