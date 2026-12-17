module DGamma.R268ReadOwnerForRibbon

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266ResidualTerminal
import DGamma.R268ImageRibbon
import DGamma.R268OwnerForRibbon
import DGamma.R268ReadOwner
import DGamma.R268ReadOwnerBoundary
import DGamma.R268TerminalOwner

%default total
%unbound_implicits off

||| Take the first actual image, not the least ordinal after a sort. An
||| empty kept roster still permits reading the original owner's residue.
public export
0 r268ReadOwnerForRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, at, crossed : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (terminal : R266ResidualTerminal old) ->
  (remaining : R268TerminalOwner core crossed terminal) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon (cursorTrace (rootCursor (terminalRoot terminal))) points) ->
  R268OwnerForRibbon terminal remaining ribbon
r268ReadOwnerForRibbon terminal remaining R268ImagesEnd = r268ReadOwner terminal remaining
r268ReadOwnerForRibbon terminal remaining (R268ImageThen first _) = r268ReadOwnerBoundary terminal remaining first
