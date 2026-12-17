module DGamma.R259LicenseNativeFirst

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R258MovedRootOrigin
import DGamma.R259ActivationKind
import DGamma.R259HeadLicense
import Decidable.Equality

%default total
%unbound_implicits off

||| Build an explicit cursor on this very producer result and its sealed
||| head. This does not identify it with any separately packaged cursor.
public export
0 r259LicenseNativeFirst : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (suffix : Transitions last final) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix diamond) ->
  {root : name} -> {component : Component key value world error} -> {request : Action name key value world error} -> {tag : RuleTag} ->
  transitionAction left = OInsert root Root component -> transitionTag left = OInsertTag ->
  PaperActivationStep right -> UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (view : R240SuffixHead (replayedSuffix node) request) -> transitionTag (suffixHead view) = tag ->
  R259ActivationKind request tag -> Not (transitionActor (suffixHead view) = root) ->
  (earlyEnd : SystemState name key value world error) ->
  checkedApplyAction @{nameEq} @{keyEq} request (swappedMiddle diamond) = Just (tag, earlyEnd) ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component
    (transitionCount front) (S (transitionCount front)) **
    (the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (replayedFinal node ** swappedTrace node),
      R259HeadLicense packet request tag))
r259LicenseNativeFirst {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {root} {component}
    source front left right suffix diamond node rootAction rootTag activation unique view tagExact kind other earlyEnd checked =
  (MkR258RootCursor
    (MkO19ReachedCursor (replayedFinal node) (swappedTrace node) (swappedPremises node)
      (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq one unique) one)
    observedSite (r258MovedRootOrigin node observedSite)
    (swappedSameExternalInputs node) **
      (Refl, MkR259HeadLicense (suffixNext view) (suffixHead view) (suffixRest view) (suffixSplit view)
        (suffixAction view) tagExact kind other earlyEnd checked))
  where
    0 one : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (swappedTrace node)
    one = FiniteAdjacentSwapStep source front left right suffix
      (AdjacentOrchestrationActivation left right (PaperInsertStep rootAction) activation)
      diamond node (swappedTrace node) FiniteAdjacentSwapDone

    0 observedSite : R239MeasuredSite (OInsert root Root component) OInsertTag
      (S (transitionCount front)) (swappedTrace node)
    observedSite = MkR239MeasuredSite (MkLocatedActionOccurrence (swappedMiddle diamond) (swappedFinal diamond)
      (appendTransitions front (MoreTransitions (movedRight diamond) NoTransitions))
      (movedLeft diamond) (replayedSuffix node) (trans (movedLeftAction diamond) rootAction)
      (trans (appendTransitionsAssociative front (MoreTransitions (movedRight diamond) NoTransitions)
        (MoreTransitions (movedLeft diamond) (replayedSuffix node))) (sym (swappedDecomposition node))))
      (transitionPrefixLength front (movedRight diamond)) (trans (movedLeftTag diamond) rootTag)
