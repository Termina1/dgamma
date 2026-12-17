module DGamma.R268ReadOwnerBoundary

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268CompareAt
import DGamma.R268EdgeWord
import DGamma.R268InspectBoundary
import DGamma.R268JoinCuts
import DGamma.R268NativeCut
import DGamma.R268OwnerBoundary
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268TerminalOwner

%default total
%unbound_implicits off

||| Use the measured root and source residue sites, not a purported owner
||| endpoint. Both comparisons refer to the first image's physical slot.
public export
0 r268ReadOwnerBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, at, crossed : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (terminal : R266ResidualTerminal old) ->
  (remaining : R268TerminalOwner core crossed terminal) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {imageAt : Nat} ->
  (image : R239MeasuredSite request tag imageAt (cursorTrace (rootCursor (terminalRoot terminal)))) ->
  R268OwnerBoundary terminal remaining image
r268ReadOwnerBoundary terminal remaining {imageAt} image = observe (r268ReadOwner terminal remaining)
  where
    0 observe : R268ReadWord (cutBack (r268AfterMeasured (rootSite (terminalRoot terminal))))
      (r268EdgeWord (cutBack (originalOwnerSplit remaining))) -> R268OwnerBoundary terminal remaining image
    observe ownerRead = MkR268OwnerBoundary ownerRead (r268CompareAt imageAt (residualEndAt terminal))
      (r268InspectBoundary (cursorTrace (rootCursor (terminalRoot terminal)))
        (r268JoinCuts (r268AfterMeasured (rootSite (terminalRoot terminal))) (readSplit ownerRead)) image)
