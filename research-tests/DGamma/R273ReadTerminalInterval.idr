module DGamma.R273ReadTerminalInterval

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R272TerminalOpeningSites
import DGamma.R273PendingInterval
import DGamma.R273ReadPendingInterval

%default total
%unbound_implicits off

||| Use the measured opening of the sweep and the supplied terminal
||| cursor's pending site, not a second selection by owner or root name.
public export
0 r273ReadTerminalInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, firstPending, terminalPending : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (sites : R272TerminalOpeningSites owner root component beginAt firstPending terminalPending tape) ->
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag terminalPending tape) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  R273PendingInterval nameEq keyEq owner root component beginAt terminalPending pending
r273ReadTerminalInterval {terminalPending} sites pending aligned =
  r273ReadPendingInterval (reachedBegin sites) pending
    (transitive (lteSuccRight (beginBeforeOpeningFinish sites))
      (replace {p = \at => LTE at terminalPending} (sym (finishJustBeforeOriginalPending sites))
        (openedPendingLeTerminal sites))) aligned
