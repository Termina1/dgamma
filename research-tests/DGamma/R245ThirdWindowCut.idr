module DGamma.R245ThirdWindowCut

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

||| Explicit common cut for the actual two-root-crossing prefix and the
||| later terminal crossing. The suffix seal stays available through its
||| node; neither whole-owner coverage nor a fourth node is a field.
public export
record R245ThirdWindowCut
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error}
  (source : Transitions initial sourceEnd) (earlier : Transitions initial coreStart) (core : Transitions coreStart cut)
  (originalTail : Transitions oldTailStart originalEnd)
  (actor, root : name) (component : Component key value world error) where
  constructor MkR245ThirdWindowCut
  windowSecondEnd : SystemState name key value world error
  windowSecondTape : Transitions initial windowSecondEnd
  windowRootSteps : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source windowSecondTape
  0 windowRootStepCount : finiteAdjacentSwapNodeCount windowRootSteps = 2
  windowSecondSegments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component windowSecondTape
  windowThirdNode : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component windowSecondSegments
