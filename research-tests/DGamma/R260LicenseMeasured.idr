module DGamma.R260LicenseMeasured

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259ActivationKind
import DGamma.R259HeadLicense
import DGamma.R260HeadFromMeasured
import DGamma.R260LicenseAdvance
import DGamma.R260LicenseBegin
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret one measured activation at the actual reached root. Geometry
||| selects the checked edge; A/B derive its earlier guard, not vice versa.
public export
0 r260LicenseMeasured : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  R259ActivationKind request tag -> Not (actionOwner request = root) ->
  R239MeasuredSite request tag (S position) (cursorTrace (rootCursor packet)) ->
  R259HeadLicense packet request tag
r260LicenseMeasured {name} {key} {world} {error} {value} {root} {position} packet kind distinct site =
  consume kind distinct (r260HeadFromMeasured (cursorTrace (rootCursor packet))
    (beforeActionOccurrence (actualOccurrence (rootSite packet))) (locatedTransition (actualOccurrence (rootSite packet)))
    (afterActionOccurrence (actualOccurrence (rootSite packet))) (actionOccurrenceDecomposition (actualOccurrence (rootSite packet)))
    position (actualOrdinal (rootSite packet)) site)
  where
    0 consume : {label : Action name key value world error} -> {rule : RuleTag} ->
      R259ActivationKind label rule -> Not (actionOwner label = root) ->
      (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) label ** transitionTag (suffixHead head) = rule) ->
      R259HeadLicense packet label rule
    consume (R259Begin actor) other (view ** native) = r260LicenseBegin packet actor
      (suffixHead view) (suffixRest view) (suffixSplit view) (suffixAction view) native other
    consume (R259Iter actor) other (view ** native) = r260LicenseAdvance packet actor
      (suffixHead view) (suffixRest view) (suffixSplit view) (suffixAction view) LIterTag native (Left Refl) other
    consume (R259Finish actor) other (view ** native) = r260LicenseAdvance packet actor
      (suffixHead view) (suffixRest view) (suffixSplit view) (suffixAction view) LFinishTag native (Right Refl) other
