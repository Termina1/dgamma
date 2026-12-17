module DGamma.R213RegistrationSpine

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.CP3
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only these action/tag combinations can begin parent recovery.
public export
recoveryOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> RuleTag -> Maybe name
recoveryOwner (LLeave parent) tag = Just parent
recoveryOwner (LDivert parent) tag = Just parent
recoveryOwner (LAdvance parent) LDivertTag = Just parent
recoveryOwner (LAdvance parent) LRaiseTag = Just parent
recoveryOwner _ _ = Nothing

||| Native recovery evidence implies the scalar classification on this edge.
export
0 recoveryOwnerSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, next : SystemState name key value world error} ->
  (step : Transition first next) -> (parent : name) ->
  ParentRecoveryStep parent step ->
  recoveryOwner (transitionAction step) (transitionTag step) = Just parent
recoveryOwnerSound step parent (ParentLeaves action) = rewrite action in Refl
recoveryOwnerSound step parent (ParentDivertsBefore action) = rewrite action in Refl
recoveryOwnerSound step parent (ParentDivertsAfter action tag) = rewrite action in rewrite tag in Refl
recoveryOwnerSound step parent (ParentRaises action tag) = rewrite action in rewrite tag in Refl

||| Scan exactly the supplied suffix. A positive result rejects recovery at
||| every native head, without comparing checked evaluator proof fields.
public export
0 scanNoParentRecovery : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name => (parent : name) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> Maybe (NoParentRecovery parent trace)
scanNoParentRecovery parent NoTransitions = Just NoParentRecoveryEnd
scanNoParentRecovery parent (MoreTransitions step rest) =
  case decEq (recoveryOwner (transitionAction step) (transitionTag step)) (Just parent) of
    Yes recovery => Nothing
    No excluded => case scanNoParentRecovery parent rest of
      Nothing => Nothing
      Just tail => Just (NoParentRecoveryStep step rest
        (\observed => excluded (recoveryOwnerSound step parent observed)) tail)

public export
0 observedRetirement : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name => (action : Action name key value world error) -> (child : name) ->
  Maybe (action = ORetire child)
observedRetirement (ORetire found) child = case decEq found child of
  Yes exact => Just (cong ORetire exact)
  No different => Nothing
observedRetirement _ _ = Nothing

||| Scan to a concrete child retirement, rejecting any preceding recovery of
||| its parent. The successful index is exactly the traversed MoreTransitions.
public export
0 scanChildRetires : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name => (parent, child : name) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> Maybe (ChildRetiresBeforeRecovery parent child trace)
scanChildRetires parent child NoTransitions = Nothing
scanChildRetires parent child (MoreTransitions step rest) =
  case observedRetirement (transitionAction step) child of
    Just action => Just (ChildRetiresNow step rest action)
    Nothing => case decEq (recoveryOwner (transitionAction step) (transitionTag step)) (Just parent) of
      Yes recovery => Nothing
      No excluded => case scanChildRetires parent child rest of
        Nothing => Nothing
        Just later => Just (ChildRetiresLater step rest
          (\observed => excluded (recoveryOwnerSound step parent observed)) later)

||| A root license or the actual installed iterator yield, as appropriate.
||| No future annotation or RegistrationStepDiscipline is carried on this
||| input; the output's suffix-indexed retirement provenance is computed.
public export
data LicensedActions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  SystemState name key value world error ->
  SystemState name key value world error -> Type where
  LicensedEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {state : SystemState name key value world error} ->
    LicensedActions protocol nameEq keyEq state state
  LicensedHead :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, next, last : SystemState name key value world error} ->
    (action : Action name key value world error) -> (tag : RuleTag) ->
    (checked : checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, next)) ->
    (0 license : RegistrationStepProvenance protocol nameEq action first) ->
    LicensedActions protocol nameEq keyEq next last ->
    LicensedActions protocol nameEq keyEq first last

||| Native edges are emitted from the same head fields, not reconstructed
||| by comparing against a trace previously built by a different producer.
public export
licensedTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} ->
  LicensedActions protocol nameEq keyEq first last -> Transitions first last
licensedTrace LicensedEnd = NoTransitions
licensedTrace {nameEq} {keyEq} (LicensedHead action tag checked license rest) =
  MoreTransitions (Fired nameEq keyEq action tag checked) (licensedTrace rest)

public export
0 licensedAlignment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} ->
  (plan : LicensedActions protocol nameEq keyEq first last) ->
  AlignedTransitions name key world error value nameEq keyEq (licensedTrace plan)
licensedAlignment LicensedEnd = AlignedEnd
licensedAlignment (LicensedHead action tag checked license rest) =
  AlignedStep action tag checked (licensedTrace rest) (licensedAlignment rest)

public export
0 scanRegistrationHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {first, next, last : SystemState name key value world error} ->
  (action : Action name key value world error) ->
  RegistrationStepProvenance protocol nameEq action first ->
  (rest : Transitions next last) -> Maybe (RegistrationStepDiscipline protocol nameEq action first rest)
scanRegistrationHead protocol nameEq (OInsert child Root component) rank rest = Just rank
scanRegistrationHead protocol nameEq (OInsert child (ChildOf parent) component) licensed rest =
  case scanNoParentRecovery @{nameEq} parent rest of
    Just recoveryFree => Just (licensed, ParentDoesNotRecover recoveryFree)
    Nothing => case scanChildRetires @{nameEq} parent child rest of
      Just retired => Just (licensed, ChildRetiredBeforeParent retired)
      Nothing => Nothing
scanRegistrationHead protocol nameEq (ORetire n) _ rest = Just ()
scanRegistrationHead protocol nameEq (ORemove n) _ rest = Just ()
scanRegistrationHead protocol nameEq (LBegin n) _ rest = Just ()
scanRegistrationHead protocol nameEq (LAdvance n) _ rest = Just ()
scanRegistrationHead protocol nameEq (LDivert n) _ rest = Just ()
scanRegistrationHead protocol nameEq (LLeave n) _ rest = Just ()
scanRegistrationHead protocol nameEq (LUnload n) _ rest = Just ()

||| Stronger input constructor than a concrete indexed witness: over any
||| licensed native action spine we recover the full discipline if scanning
||| succeeds. Recursion owns the exact suffix, including its checked fields.
public export
0 scanLicensedDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} ->
  (plan : LicensedActions protocol nameEq keyEq first last) ->
  Maybe (RegistrationDiscipline protocol nameEq (licensedTrace plan))
scanLicensedDiscipline LicensedEnd = Just RegistrationDisciplineEnd
scanLicensedDiscipline {protocol} {nameEq} {keyEq} (LicensedHead action tag checked license rest) =
  case scanRegistrationHead protocol nameEq action license (licensedTrace rest) of
    Nothing => Nothing
    Just head => case scanLicensedDiscipline rest of
      Nothing => Nothing
      Just tail => Just (RegistrationDisciplineStep
        (Fired nameEq keyEq action tag checked) (licensedTrace rest) head tail)

||| Prepend a licensed segment to its literal continuation; licenses depend
||| only on the source cut. Future provenance is rescanned on the joined word.
public export
licensedAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, middle, last : SystemState name key value world error} ->
  LicensedActions protocol nameEq keyEq first middle ->
  LicensedActions protocol nameEq keyEq middle last ->
  LicensedActions protocol nameEq keyEq first last
licensedAppend LicensedEnd tail = tail
licensedAppend (LicensedHead action tag checked license rest) tail =
  LicensedHead action tag checked license (licensedAppend rest tail)

||| Erase just the native evaluator guard while retaining the computed
||| endpoint; this is not a second run with a guessed full-state equality.
public export
licensedNext : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name => DecEq key =>
  (first : SystemState name key value world error) ->
  Action name key value world error -> SystemState name key value world error
licensedNext first action = case checkedApplyAction action first of
  Nothing => first
  Just (tag, next) => next

||| A scalar check avoids making every literal producer compare two
||| computed registry states or proof-bearing accumulators.
public export
0 checkedEdgeByTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name => DecEq key =>
  (first : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  map fst (checkedApplyAction action first) = Just tag ->
  checkedApplyAction action first = Just (tag, licensedNext first action)
checkedEdgeByTag first action tag passed =
  select (checkedApplyAction action first) Refl passed
  where
    0 select : (result : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction action first = result -> map fst result = Just tag ->
      checkedApplyAction action first = Just (tag, licensedNext first action)
    select Nothing known accepted = case accepted of Refl impossible
    select (Just (actual, next)) known accepted = case accepted of
      Refl => rewrite known in Refl

public export
0 licensedPut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  (first : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  map fst (checkedApplyAction @{nameEq} @{keyEq} action first) = Just tag ->
  RegistrationStepProvenance protocol nameEq action first ->
  {last : SystemState name key value world error} ->
  LicensedActions protocol nameEq keyEq (licensedNext @{nameEq} @{keyEq} first action) last ->
  LicensedActions protocol nameEq keyEq first last
licensedPut {nameEq} {keyEq} first action tag passed license tail =
  LicensedHead action tag (checkedEdgeByTag @{nameEq} @{keyEq} first action tag passed) license tail

||| Positive scalar scan results extract exact indexed discipline, with no
||| oracle for a child or proof equality between checked transition fields.
public export
0 checkedLicensedDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} ->
  (plan : LicensedActions protocol nameEq keyEq first last) ->
  isJust (scanLicensedDiscipline plan) = True ->
  RegistrationDiscipline protocol nameEq (licensedTrace plan)
checkedLicensedDiscipline plan = extract (scanLicensedDiscipline plan)
  where
    0 extract : (result : Maybe (RegistrationDiscipline protocol nameEq (licensedTrace plan))) ->
      isJust result = True -> RegistrationDiscipline protocol nameEq (licensedTrace plan)
    extract Nothing passed = case passed of Refl impossible
    extract (Just discipline) passed = discipline

||| The rank premise is already stored by the license producer, independently
||| of whether a future suffix passes the retirement scanner.
public export
0 licensedProvenance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} ->
  (plan : LicensedActions protocol nameEq keyEq first last) ->
  RegistrationProvenance protocol nameEq (licensedTrace plan)
licensedProvenance LicensedEnd = RegistrationProvenanceEnd
licensedProvenance {nameEq} {keyEq} (LicensedHead action tag checked license rest) =
  RegistrationProvenanceStep (Fired nameEq keyEq action tag checked) (licensedTrace rest)
    license (licensedProvenance rest)
