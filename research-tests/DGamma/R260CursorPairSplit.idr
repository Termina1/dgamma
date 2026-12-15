module DGamma.R260CursorPairSplit

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the exact physical head equation to the whole reached tape.
public export
0 r260CursorPairSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {last : SystemState name key value world error} ->
  (edge : Transition (actionAfterState (actualOccurrence (rootSite packet))) last) ->
  (rest : Transitions last (cursorFinal (rootCursor packet))) ->
  MoreTransitions edge rest = afterActionOccurrence (actualOccurrence (rootSite packet)) ->
  appendTransitions (beforeActionOccurrence (actualOccurrence (rootSite packet)))
    (MoreTransitions (locatedTransition (actualOccurrence (rootSite packet))) (MoreTransitions edge rest)) = cursorTrace (rootCursor packet)
r260CursorPairSplit packet edge rest exact =
  trans (cong (\tail => appendTransitions (beforeActionOccurrence (actualOccurrence (rootSite packet)))
    (MoreTransitions (locatedTransition (actualOccurrence (rootSite packet))) tail)) exact)
    (actionOccurrenceDecomposition (actualOccurrence (rootSite packet)))
