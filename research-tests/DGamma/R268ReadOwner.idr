module DGamma.R268ReadOwner

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268ConsumeWord
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268ResidueSites
import DGamma.R268TerminalOwner

%default total
%unbound_implicits off

||| Factor the terminal suffix immediately after the pending root. Its
||| covered prefix has precisely the labels and width of the surviving
||| source owner residue, even on a tape ending at the first refusal.
public export
0 r268ReadOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, at, crossed : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (terminal : R266ResidualTerminal old) ->
  (remaining : R268TerminalOwner core crossed terminal) ->
  R268ReadWord (cutBack (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (r268EdgeWord (cutBack (originalOwnerSplit remaining)))
r268ReadOwner terminal remaining =
  r268ConsumeWord (cursorTrace (rootCursor (terminalRoot terminal)))
    (cutFront (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (cutBack (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (cutExact (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (S (residualEndAt terminal)) (cutWidth (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (r268ResidueSites (cutBack (originalOwnerSplit remaining)) (terminalOwnerSites remaining))
