module DGamma.R265ReachedHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R260HeadFromMeasured
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the right edge and real remaining suffix of the reached pair.
||| The measured site discharges the nonempty and label obligations.
public export
0 r265ReachedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  R239MeasuredSite request tag (S position) (cursorTrace (rootCursor packet)) ->
  (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request **
    transitionTag (suffixHead head) = tag)
r265ReachedHead {position} packet site =
  r260HeadFromMeasured (cursorTrace (rootCursor packet)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
    (locatedTransition (actualOccurrence (rootSite packet))) (afterActionOccurrence (actualOccurrence (rootSite packet)))
    (actionOccurrenceDecomposition (actualOccurrence (rootSite packet))) position (actualOrdinal (rootSite packet)) site
