module DGamma.R268OwnerForRibbon

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268EdgeWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268OwnerBoundary
import DGamma.R268ReadWord
import DGamma.R268TerminalOwner

%default total
%unbound_implicits off

||| When an image is present, bind the owner window specifically to its
||| leftmost source-listed image. With no images, still read the owner
||| residue, but supply no fictitious attachment cut.
public export
0 R268OwnerForRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, at, crossed : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (terminal : R266ResidualTerminal old) ->
  R268TerminalOwner core crossed terminal -> {points : List Nat} ->
  R268ImageRibbon (cursorTrace (rootCursor (terminalRoot terminal))) points -> Type
R268OwnerForRibbon terminal remaining R268ImagesEnd =
  R268ReadWord (cutBack (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (r268EdgeWord (cutBack (originalOwnerSplit remaining)))
R268OwnerForRibbon terminal remaining (R268ImageThen first _) = R268OwnerBoundary terminal remaining first
