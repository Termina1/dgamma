module DGamma.R244TerminalFinite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import Decidable.Equality

%default total
%unbound_implicits off

||| The terminal crossing is one genuine A/A node whose result owns the
||| tape, and whose right input is the Begin physically followed by Finish.
public export
0 r244TerminalFinite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  (reached : Transitions initial reachedEnd) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq reached (swappedTrace (terminalResult node))
r244TerminalFinite {earlier} reached segments (MkR244TerminalSwap boundary activation diamond result) =
  FiniteAdjacentSwapStep reached (appendTransitions earlier (ownerBeforeLast boundary))
    (ownerTerminal boundary) (segmentOpening segments)
    (MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments)))
    (AdjacentActivationActivation (ownerTerminal boundary) (segmentOpening segments) activation
      (PaperBeginStep (segmentOpeningAction segments) (segmentOpeningTag segments)))
    diamond result (swappedTrace result) FiniteAdjacentSwapDone
