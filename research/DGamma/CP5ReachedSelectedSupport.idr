module DGamma.CP5ReachedSelectedSupport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalAdvanceOrigin
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ExactSelectedPrograms
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the checked physical cut at an actual slot; neither prefix nor
||| edge is replayed. Lemma 71 (paper lines 2235–2260).
export
0 reachedLocatedEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, before, afterState : SystemState name key value world error} ->
  (trace : Transitions initial final) -> (hop : Transition before afterState) ->
  OccursIn hop trace -> LocatedActionOccurrence (transitionAction hop) trace
reachedLocatedEdge NoTransitions hop absent = void (noOccurrenceInEmpty absent)
reachedLocatedEdge (MoreTransitions {first} {middle} hop tail) hop OccursHere =
  MkLocatedActionOccurrence first middle NoTransitions hop tail Refl Refl
reachedLocatedEdge (MoreTransitions first tail) hop (OccursLater later) =
  case reachedLocatedEdge tail hop later of
    MkLocatedActionOccurrence start finish prior actual suffix action split =>
      MkLocatedActionOccurrence start finish (MoreTransitions first prior) actual suffix action
        (cong (MoreTransitions first) split)
