module DGamma.R284MovedLeftSite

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

||| The actual returned image of the crossed left edge, with the same
||| action index and tag and with the literal hop's physical pullback.
public export
record R284MovedLeftSite
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {rightOwner : name}
  {first, sourceLast : SystemState name key value world error} {source : Transitions first sourceLast}
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source}
  {leftRequest, rightRequest : Action name key value world error}
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)}
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)}
  (accepted : R284CertifiedOA prior left right rightOwner) where
  constructor MkR284MovedLeftSite
  movedLeft : LocatedActionOccurrence leftRequest (cursorTrace (nextCursor (DPair.fst accepted)))
  0 movedLeftAt : locatedActionOrdinal movedLeft = S (locatedActionOrdinal left)
  0 movedLeftHopOrigin : locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep (DPair.fst accepted)))) movedLeft) = locatedActionOrdinal left
  0 movedLeftTag : transitionTag (locatedTransition movedLeft) = transitionTag (locatedTransition left)
