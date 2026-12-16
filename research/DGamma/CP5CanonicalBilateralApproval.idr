module DGamma.CP5CanonicalBilateralApproval

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralCatalogue
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalNativeTag
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R9LocatedBirthDiscipline
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 wordApprovalFromBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  (label : Nat -> Action name key value world error) -> (permit : (i : Nat) -> ActionCatalogEntries protocol (label i)) ->
  (ids : List Nat) -> (word : CanonicalWord ne ke (map label ids) trace) -> RegistrationDiscipline protocol ne trace ->
  ((i : Nat) -> Elem i ids -> (child, parent : name) -> (component : Component key value world error) ->
    (shape : label i = OInsert child (ChildOf parent) component) ->
    (birth : LocatedGeneratedRegistration child parent component trace) ->
    (actual : ParentRegistrationYield protocol ne parent component (registrationBefore birth)) ->
    ActualTagApproved protocol ne (OInsert child (ChildOf parent) component)
      {cut = registrationBefore birth} (replace {p = ActionCatalogEntries protocol} shape (permit i)) actual) ->
  WordTagsApproved protocol word (readWordCatalog {protocol} label permit ids)
wordApprovalFromBirths {name} {key} {world} {error} {value} {protocol} {ne} {ke} {initial} {end} {trace} label permit ids word disc allow =
  build ids word disc NoTransitions Refl (\_, at => at)
  where
    0 build : {cut : SystemState name key value world error} -> {remaining : Transitions cut end} ->
      (suffix : List Nat) -> (native : CanonicalWord ne ke (map label suffix) remaining) -> RegistrationDiscipline protocol ne remaining ->
      (prior : Transitions initial cut) -> appendTransitions prior remaining = trace ->
      ((i : Nat) -> Elem i suffix -> Elem i ids) -> WordTagsApproved protocol native (readWordCatalog {protocol} label permit suffix)
    build [] WordEnd RegistrationDisciplineEnd prior split readID = ()
    build {cut} (i :: more) (WordStep {middle} _ tag checked rest next) (RegistrationDisciplineStep _ _ current later) prior split readID =
      case atHead (label i) Refl current of
        (actual ** approved) => (actual ** (approved, build more next later (appendTransitions prior (MoreTransitions currentEdge NoTransitions))
          (trans (appendTransitionsAssociative prior (MoreTransitions currentEdge NoTransitions) rest) split) (\n, at => readID n (There at))))
      where
        0 currentEdge : Transition cut middle
        currentEdge = Fired ne ke (label i) tag checked

        0 atHead : (action : Action name key value world error) -> (same : label i = action) ->
          RegistrationStepDiscipline protocol ne action cut rest ->
          (actual : RegistrationStepProvenance protocol ne action cut **
            ActualTagApproved protocol ne action {cut} (replace {p = ActionCatalogEntries protocol} same (permit i)) actual)
        atHead (OInsert a Root c) same orig = (orig ** ())
        atHead (OInsert a (ChildOf p) c) same (orig, _) = (orig ** allow i (readID i Here) a p c same
          (MkLocatedGeneratedRegistration cut middle prior currentEdge rest same split) orig)
        atHead (ORetire _) _ _ = (() ** ())
        atHead (ORemove _) _ _ = (() ** ())
        atHead (LBegin _) _ _ = (() ** ())
        atHead (LAdvance _) _ _ = (() ** ())
        atHead (LDivert _) _ _ = (() ** ())
        atHead (LLeave _) _ _ = (() ** ())
        atHead (LUnload _) _ _ = (() ** ())
