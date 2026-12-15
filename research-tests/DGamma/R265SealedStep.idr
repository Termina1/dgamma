module DGamma.R265SealedStep

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual O/O node on this reached pair. Its suffix is the native
||| remainder of the reached tape, not a reconstruction of a bundle.
public export
record R265SealedStep
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position : Nat}
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position)
  {request : Action name key value world error}
  (view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request) where
  constructor MkR265SealedStep
  0 sealedRight : PaperOrchestrationStep (suffixHead view)
  sealedDiamond : LocalRelationalDiamond name key world error value nameEq keyEq
    (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view)
  sealedReplay : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace (rootCursor packet))
    (beforeActionOccurrence (actualOccurrence (rootSite packet))) (locatedTransition (actualOccurrence (rootSite packet)))
    (suffixHead view) (suffixRest view) sealedDiamond
