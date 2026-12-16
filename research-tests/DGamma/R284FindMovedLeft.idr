module DGamma.R284FindMovedLeft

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
import DGamma.R284MovedLeftSite

%default total
%unbound_implicits off

||| Forward-read the crossed left edge itself, not a candidate request.
||| The certified singleton sends its original local position p to p+1
||| and retains the actual action and tag. Do not equate any mapped pair.
public export
0 r284FindMovedLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (accepted : R284CertifiedOA prior left right rightOwner) ->
  R284MovedLeftSite accepted
r284FindMovedLeft {left} (step ** cert) =
  case r246TypedForwardReadback (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep step)) left of
    (moved ** (sourceSlot, tag, _)) => case cert of
      (_, _, _, relation) =>
        MkR284MovedLeftSite moved
          (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal moved) _ _ _
            (relation moved) AdjacentMovedLeftOrdinal sourceSlot) sourceSlot tag
