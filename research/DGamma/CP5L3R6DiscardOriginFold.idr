module DGamma.CP5L3R6DiscardOriginFold

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6DiscardIndexBirthAdvance
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R6ScannerDiscardHead
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R6ScannerDiscardPrepend
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any outgoing discarded stamp back to the exact discard constructor,
||| unless already incoming. Preserve the actual activation's parent insertion.
export
0 l3r6DiscardOriginFold :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState, start, end : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (ordinal : Nat) -> (index : RegistrationIndexState name) ->
  (segment : Transitions start end) -> {finalIndex : RegistrationIndexState name} ->
  (scan : L3R6DiscardSideScan nameEq ordinal index segment finalIndex) ->
  (0 embed : (action : Action name key value world error) -> LocatedActionOccurrence action segment -> LocatedActionOccurrence action whole) ->
  (0 embedded : (action : Action name key value world error) -> (occurrence : LocatedActionOccurrence action segment) ->
    locatedActionOrdinal (embed action occurrence) = ordinal + locatedActionOrdinal occurrence) ->
  (0 births : RegistrationIndexBirths name key world error value whole index) ->
  (stamp : RegistrationGeneration name) -> (0 member : Elem stamp (indexedDeletedGenerations finalIndex)) ->
  Either (Elem stamp (indexedDeletedGenerations index))
    (L3R6ScannerDiscardOrigin name key world error value nameEq whole ordinal segment stamp)
l3r6DiscardOriginFold nameEq whole ordinal index _ L3R6DiscardSideEnd embed embedded births stamp member = Left member
l3r6DiscardOriginFold {name} {key} {world} {error} {value} nameEq whole ordinal
  (MkRegistrationIndexState live activations counts deleted) _ (L3R6DiscardSideSkip action step rest exact later) embed embedded births stamp member =
  case l3r6DiscardOriginFold nameEq whole (S ordinal) (advanceRegistrationIndex @{nameEq} ordinal action (MkRegistrationIndexState live activations counts deleted)) rest later
      (\wanted, occurrence => embed wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
      (\wanted, occurrence => trans (embedded wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
        (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest wanted occurrence))
          (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
      (registrationIndexBirthAction name key world error value nameEq whole ordinal action (MkRegistrationIndexState live activations counts deleted)
        (embed action (MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl))
        (trans (embedded action (MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl))
          (plusZeroRightNeutral ordinal)) births) stamp member of
    Left previous => Left (skipMember action previous)
    Right located => Right (l3r6ScannerDiscardPrepend nameEq whole ordinal step rest stamp located)
  where
    0 skipMember : (operation : Action name key value world error) ->
      Elem stamp (indexedDeletedGenerations (advanceRegistrationIndex @{nameEq} ordinal operation
        (MkRegistrationIndexState live activations counts deleted))) -> Elem stamp deleted
    skipMember (OInsert child Root component) previous = previous
    skipMember (OInsert child (ChildOf parent) component) previous = previous
    skipMember (ORetire owner) previous = previous
    skipMember (ORemove owner) previous = previous
    skipMember (LBegin owner) previous = replace {p = Elem stamp}
      (beginHistory owner (lookupCurrentGeneration @{nameEq} owner live) Refl) previous
      where
        0 beginHistory : (selected : name) -> (observed : Maybe (RegistrationGeneration name)) ->
          lookupCurrentGeneration @{nameEq} selected live = observed ->
          indexedDeletedGenerations (advanceRegistrationIndex @{nameEq} ordinal
            (the (Action name key value world error) (LBegin selected))
            (MkRegistrationIndexState live activations counts deleted)) = deleted
        beginHistory selected Nothing exact = rewrite exact in Refl
        beginHistory selected (Just generation) exact = rewrite exact in Refl
    skipMember (LAdvance owner) previous = previous
    skipMember (LDivert owner) previous = previous
    skipMember (LLeave owner) previous = previous
    skipMember (LUnload owner) previous = previous
l3r6DiscardOriginFold {name} {key} {world} {error} {value} nameEq whole ordinal
  (MkRegistrationIndexState live activations counts deleted) _ (L3R6DiscardSideClosed {child} {parent} {component} step rest exact discarded later) embed embedded births stamp member =
  case l3r6DiscardOriginFold nameEq whole (S ordinal) (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component (MkRegistrationIndexState live activations counts deleted)) rest later
      (\wanted, occurrence => embed wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
      (\wanted, occurrence => trans (embedded wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
        (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest wanted occurrence))
          (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
      (l3r6DiscardIndexBirthAdvance nameEq whole ordinal (MkRegistrationIndexState live activations counts deleted) child parent component
        (embed (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl))
        (trans (embedded (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl))
          (plusZeroRightNeutral ordinal)) births) stamp member of
    Left Here => Right (l3r6ScannerDiscardHead nameEq whole ordinal (MkRegistrationIndexState live activations counts deleted) child parent component step rest exact discarded births)
    Left (There previous) => Left previous
    Right located => Right (l3r6ScannerDiscardPrepend nameEq whole ordinal step rest stamp located)
l3r6DiscardOriginFold {name} {key} {world} {error} {value} nameEq whole ordinal
  (MkRegistrationIndexState live activations counts deleted) _ (L3R6DiscardSideRetained {child} {parent} {component} step rest exact retained later) embed embedded births stamp member =
  case l3r6DiscardOriginFold nameEq whole (S ordinal) (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component (MkRegistrationIndexState live activations counts deleted)) rest later
      (\wanted, occurrence => embed wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
      (\wanted, occurrence => trans (embedded wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
        (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest wanted occurrence))
          (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
      (registrationSurvivingBirthsObserved name key world error value nameEq whole ordinal child parent component
        live activations counts deleted
        (embed (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl))
        (trans (embedded (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl))
          (plusZeroRightNeutral ordinal)) births (lookupParentActivation @{nameEq} parent activations) Refl) stamp member of
    Left previous => Left (replace {p = Elem stamp}
      (retainedHistory (lookupParentActivation @{nameEq} parent activations) Refl) previous)
    Right located => Right (l3r6ScannerDiscardPrepend nameEq whole ordinal step rest stamp located)
  where
    0 retainedHistory : (observed : Maybe (RegistrationActivation name)) ->
      lookupParentActivation @{nameEq} parent activations = observed ->
      indexedDeletedGenerations (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component
        (MkRegistrationIndexState live activations counts deleted)) = deleted
    retainedHistory Nothing exact = rewrite exact in Refl
    retainedHistory (Just activation) exact = rewrite exact in Refl
