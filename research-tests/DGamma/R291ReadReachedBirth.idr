module DGamma.R291ReadReachedBirth

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R264ReadRegistrationHead
import DGamma.R264RegistrationRow

%default total
%unbound_implicits off

||| Re-invert the checked Insert at this reached hit. The exact source
||| request fixes the child, parent and component, but the absence and
||| resulting fresh row come from the reached cut's own alignment.
public export
0 r291ReadReachedBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  (child : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  R264RegistrationRow nameEq keyEq child parent component (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)) ->
  R264RegistrationRow nameEq keyEq child parent component (locatedTransition hit)
r291ReadReachedBirth {name} {key} {world} {error} {value} nameEq keyEq prior
    hit@(MkLocatedActionOccurrence _ _ earlier edge rest labelled split) child parent component sourceRow =
  r264ReadRegistrationHead nameEq keyEq child parent component edge rest
    (snd (alignedAppendSplit earlier (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym split) (replayAligned (cursorBundle prior)))))
    (trans labelled (trans (sym (locatedAction
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)))
      (registrationRequest sourceRow)))
