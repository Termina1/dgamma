module DGamma.R272ReadRemainingFinish

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R266CoreSites
import DGamma.R266OccursOffset
import DGamma.R266ResidualTerminal
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R272CoreFinish

%default total
%unbound_implicits off

||| Follow the selected residual Finish via its own occurrence path to
||| the exact terminal tape slot after the pending input.
public export
0 r272ReadRemainingFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, crossed : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (terminal : R266ResidualTerminal old) -> (remaining : R268TerminalOwner core crossed terminal) ->
  (finish : R272CoreFinish owner (cutBack (originalOwnerSplit remaining))) ->
  R239MeasuredSite (LAdvance owner) LFinishTag (S (residualEndAt terminal) + r266OccursOffset (finishOccurrence finish))
    (cursorTrace (rootCursor (terminalRoot terminal)))
r272ReadRemainingFinish {owner} terminal remaining finish =
  replace {p = \request => R239MeasuredSite request LFinishTag
    (S (residualEndAt terminal) + r266OccursOffset (finishOccurrence finish)) (cursorTrace (rootCursor (terminalRoot terminal)))}
    (finishRequest finish)
    (replace {p = \tag => R239MeasuredSite (transitionAction (finishEdge finish)) tag
      (S (residualEndAt terminal) + r266OccursOffset (finishOccurrence finish)) (cursorTrace (rootCursor (terminalRoot terminal)))}
      (finishRule finish) (readCoreSite (terminalOwnerSites remaining) (finishOccurrence finish)))
