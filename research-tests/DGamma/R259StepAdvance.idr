module DGamma.R259StepAdvance

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import Decidable.Equality

%default total
%unbound_implicits off

public export
record R259StepAdvance
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position : Nat}
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) where
  constructor MkR259StepAdvance
  headEnd : SystemState name key value world error
  headEdge : Transition (actionAfterState (actualOccurrence (rootSite old))) headEnd
  headRest : Transitions headEnd (cursorFinal (rootCursor old))
  0 headExact : MoreTransitions headEdge headRest = afterActionOccurrence (actualOccurrence (rootSite old))
  crossed : R259RootCrossing name key world error value protocol nameEq keyEq (cursorTrace (rootCursor old))
    (beforeActionOccurrence (actualOccurrence (rootSite old))) (locatedTransition (actualOccurrence (rootSite old))) headEdge headRest root
  nextRoot : R258RootCursor name key world error value protocol nameEq keyEq source root component origin (S position)
  0 nextTapeExact : the (end : SystemState name key value world error ** Transitions initial end)
    (cursorFinal (rootCursor nextRoot) ** cursorTrace (rootCursor nextRoot)) =
    (replayedFinal (adjacentResult crossed) ** swappedTrace (adjacentResult crossed))
