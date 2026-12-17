module DGamma.CP5GuardLegalPhysical

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read a route from the aligned physical source itself. The embedding
||| identifies the checked edge, not just another move with the same tag.
0 readPhysicalRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, from, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {path : Transitions from cut} ->
  AlignedTransitions name key world error value ne ke path ->
  (0 embed : {0 a, b : SystemState name key value world error} -> {0 edge : Transition a b} -> OccursIn edge path -> OccursIn edge whole) ->
  GuardLegalCut ne ke whole from -> GuardLegalCut ne ke whole cut
readPhysicalRoute AlignedEnd _ reached = reached
readPhysicalRoute (AlignedStep _ _ checked _ later) embed reached =
  readPhysicalRoute later (embed . OccursLater) (GuardReached reached (CheckedGuardMove (embed OccursHere) checked))

export
0 physicalPrefixReached : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> (prior : Transitions first cut) -> (later : Transitions cut last) ->
  (0 split : appendTransitions prior later = whole) -> AlignedTransitions name key world error value ne ke whole ->
  GuardLegalCut ne ke whole cut
physicalPrefixReached {name} {key} {world} {error} {value} {ne} {ke} {whole} prior later split aligned =
  case alignedAppendSplit prior later (replace {p = AlignedTransitions _ _ _ _ _ ne ke} (sym split) aligned) of
    (prefixAligned, _) => readPhysicalRoute prefixAligned liftOccurrence GuardOrigin
  where
    0 liftOccurrence : {0 a, b : SystemState name key value world error} -> {0 edge : Transition a b} ->
      OccursIn edge prior -> OccursIn edge whole
    liftOccurrence {edge} at = replace {p = OccursIn edge} split (appendLeftOccurrenceEmbedding prior later edge at)

export
0 locatedPhysicalMove : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {action : Action name key value world error} ->
  AlignedTransitions name key world error value ne ke whole -> (located : LocatedActionOccurrence action whole) ->
  (GuardLegalCut ne ke whole (actionBeforeState located),
   GuardLegalMove ne ke whole action (transitionTag (locatedTransition located)) (actionBeforeState located) (actionAfterState located))
locatedPhysicalMove {ne} {ke} {whole} aligned (MkLocatedActionOccurrence before after pre edge post exact split) =
  case alignedAppendSplit pre (MoreTransitions edge post)
    (replace {p = AlignedTransitions _ _ _ _ _ ne ke} (sym split) aligned) of
    (_, AlignedStep found tag checked _ _) =>
      (physicalPrefixReached pre (MoreTransitions (Fired {before} {afterState = after} ne ke found tag checked) post) split aligned,
       replace {p = \a => GuardLegalMove ne ke whole a tag before after} exact
         (CheckedGuardMove (replace {p = OccursIn (Fired {before} {afterState = after} ne ke found tag checked)} split
           (l3r51OccursAfterAppend pre (MoreTransitions (Fired {before} {afterState = after} ne ke found tag checked) post) OccursHere)) checked))

||| Exact syntactic action/tag inventory of the physically checked route.
public export
0 physicalActionTags : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> Transitions first last -> List (Action name key value world error, RuleTag)
physicalActionTags NoTransitions = []
physicalActionTags (MoreTransitions edge later) = (transitionAction edge, transitionTag edge) :: physicalActionTags later

public export
0 physicalNameDict : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> Transition before afterState -> DecEq name
physicalNameDict (Fired ne _ _ _ _) = ne

public export
0 physicalKeyDict : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> Transition before afterState -> DecEq key
physicalKeyDict (Fired _ ke _ _ _) = ke

||| The actual edge of a located prefix uses the source alignment's exact
||| dictionaries. This is stronger than pointwise Eq/DecEq coincidence.
export
0 locatedPhysicalDictionaries : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {action : Action name key value world error} ->
  AlignedTransitions name key world error value ne ke whole -> (located : LocatedActionOccurrence action whole) ->
  (physicalNameDict (locatedTransition located) = ne, physicalKeyDict (locatedTransition located) = ke)
locatedPhysicalDictionaries {ne} {ke} aligned (MkLocatedActionOccurrence _ _ pre edge post _ split) =
  case alignedAppendSplit pre (MoreTransitions edge post)
    (replace {p = AlignedTransitions _ _ _ _ _ ne ke} (sym split) aligned) of
    (_, AlignedStep _ _ _ _ _) => (Refl, Refl)
