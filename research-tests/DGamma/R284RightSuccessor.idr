module DGamma.R284RightSuccessor

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA

%default total
%unbound_implicits off

||| The physical successor of the crossed right edge, paired with its
||| exact image on the returned cursor. The action index and tag survive
||| the transport; the two coordinates refer to different literal tapes.
public export
record R284RightSuccessor
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {rightOwner : name}
  {first, sourceLast : SystemState name key value world error} {source : Transitions first sourceLast}
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source}
  {leftRequest, rightRequest : Action name key value world error}
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)}
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)}
  (accepted : R284CertifiedOA prior left right rightOwner) where
  constructor MkR284RightSuccessor
  successorRequest : Action name key value world error
  priorSuccessor : LocatedActionOccurrence successorRequest (cursorTrace prior)
  returnedSuccessor : LocatedActionOccurrence successorRequest (cursorTrace (nextCursor (DPair.fst accepted)))
  0 successorBefore : locatedActionOrdinal priorSuccessor = S (locatedActionOrdinal right)
  0 successorAfter : locatedActionOrdinal returnedSuccessor = S (S (locatedActionOrdinal left))
  0 successorHopOrigin : locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep (DPair.fst accepted)))) returnedSuccessor) =
    locatedActionOrdinal priorSuccessor
  0 successorTag : transitionTag (locatedTransition returnedSuccessor) = transitionTag (locatedTransition priorSuccessor)
