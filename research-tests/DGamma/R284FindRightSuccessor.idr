module DGamma.R284FindRightSuccessor

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameOrdinalCapital
import DGamma.R246TypedForwardReadback
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284PhysicalSuccessor
import DGamma.R284RightSuccessor

%default total
%unbound_implicits off

||| Look immediately past the crossed right edge on the prior tape.
||| If there is a head, carry that occurrence by the literal certified
||| hop; it stays at the first suffix slot on the returned tape.
public export
0 r284FindRightSuccessor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (accepted : R284CertifiedOA prior left right rightOwner) ->
  Either (S (locatedActionOrdinal right) = transitionCount (cursorTrace prior)) (R284RightSuccessor accepted)
r284FindRightSuccessor {left} {right} (step ** cert) =
  case r284PhysicalSuccessor right of
    Left end => Left end
    Right (action ** following ** followingAt) =>
      case r246TypedForwardReadback (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep step)) following of
        (moved ** (sourceSlot, tag, _)) => case cert of
          (_, _, _, relation) =>
            Right (MkR284RightSuccessor action following moved followingAt
              (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal moved) _ _ _
                (relation moved) (AdjacentSuffixOrdinal reflexive)
                (trans sourceSlot (trans followingAt (sym (cong S (reachedWidth step)))))) sourceSlot tag)
