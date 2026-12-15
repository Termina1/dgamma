module DGamma.R266TerminalPosition

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266NativeAdvance
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The terminal pending root is precisely this many physical cells to
||| the right of the initial pending root, whether Done or locally stopped.
public export
0 r266TerminalPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) ->
  residualEndAt (r266ResidualEnd walk) = position + r266CrossedWidth walk
r266TerminalPosition {position} (R266WidthDone _) = sym (plusZeroRightNeutral position)
r266TerminalPosition {position} (R266WidthStop _ _ _ _) = sym (plusZeroRightNeutral position)
r266TerminalPosition {position} (R266WidthMove sites head tag crossed later) =
  read (r266ResidualEnd later) Refl (r266TerminalPosition later)
  where
    0 read : (seen : R266ResidualTerminal (returnedRoot crossed)) -> r266ResidualEnd later = seen ->
      residualEndAt (r266ResidualEnd later) = S position + r266CrossedWidth later ->
      residualEndAt (r266ResidualEnd (R266WidthMove sites head tag crossed later)) = position + S (r266CrossedWidth later)
    read (MkR266ResidualTerminal at ending history) observed counted = rewrite observed in
      trans (trans (sym (cong residualEndAt observed)) counted) (plusSuccRightSucc position (r266CrossedWidth later))
