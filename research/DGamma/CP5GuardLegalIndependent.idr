module DGamma.CP5GuardLegalIndependent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership in the source alphabet does not license a retiming. The
||| native checker must accept this exact action and rule tag at the new cut.
public export
data GuardLegalMove :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {0 initial, final : SystemState name key value world error} ->
  Transitions initial final ->
  Action name key value world error -> RuleTag ->
  SystemState name key value world error -> SystemState name key value world error -> Type where
  CheckedGuardMove :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 initial, final : SystemState name key value world error} ->
    {0 before, after, atSource, afterSource : SystemState name key value world error} ->
    {0 action : Action name key value world error} -> {0 tag : RuleTag} ->
    {0 nameEq : DecEq name} -> {0 keyEq : DecEq key} -> {0 source : Transitions initial final} ->
    {0 original : checkedApplyAction @{nameEq} @{keyEq} action atSource = Just (tag, afterSource)} ->
    (0 occurs : OccursIn (Fired {before = atSource} {afterState = afterSource} nameEq keyEq action tag original) source) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, after)) ->
    GuardLegalMove nameEq keyEq source action tag before after

||| Cuts reached from this very origin using the source alphabet. This is
||| existence of a checked route, not a claim that every interleaving is legal.
public export
data GuardLegalCut :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {0 initial, final : SystemState name key value world error} ->
  Transitions initial final -> SystemState name key value world error -> Type where
  GuardOrigin :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 initial, final : SystemState name key value world error} ->
    {0 nameEq : DecEq name} -> {0 keyEq : DecEq key} -> {0 source : Transitions initial final} ->
    GuardLegalCut nameEq keyEq source initial
  GuardReached :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 initial, final, before, after : SystemState name key value world error} ->
    {0 nameEq : DecEq name} -> {0 keyEq : DecEq key} -> {0 source : Transitions initial final} ->
    {0 action : Action name key value world error} -> {0 tag : RuleTag} ->
    GuardLegalCut nameEq keyEq source before ->
    GuardLegalMove nameEq keyEq source action tag before after ->
    GuardLegalCut nameEq keyEq source after

||| The precise current cursor, not a dormant suffix of an earlier stage.
||| The accumulator and owned rows are recovered from the current lookup.
public export
data GuardLiveCursor :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (component : Component key value world error) ->
  View name (dependencies (componentDependencies component)) ->
  StepEffect key value world error (dependencies (componentDependencies component))
    (componentProvisions component) ->
  List (StepEffect key value world error (dependencies (componentDependencies component))
    (componentProvisions component)) ->
  SystemState name key value world error -> Type where
  GuardCursorAt :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 nameEq : DecEq name} -> {0 actor : name} ->
    {0 component : Component key value world error} ->
    {0 view : View name (dependencies (componentDependencies component))} ->
    {0 step : StepEffect key value world error (dependencies (componentDependencies component))
      (componentProvisions component)} ->
    {0 rest : List (StepEffect key value world error (dependencies (componentDependencies component))
      (componentProvisions component))} ->
    {0 cut : SystemState name key value world error} ->
    {0 parent : Parent name} -> {0 retired : Bool} ->
    {0 table : OwnedTable key value (componentProvisions component)} ->
    {0 undo : LocalState key value world (componentProvisions component) ->
      LocalState key value world (componentProvisions component)} ->
    (0 found : lookupFiber @{nameEq} actor (registry cut) =
      Just (MkFiber component parent retired table (Reloading (step :: rest) undo view))) ->
    GuardLiveCursor nameEq actor component view step rest cut

||| Failure-aware (55), restricted to one reached inverse application.
||| No equality of the forward results is claimed by this yield clause.
public export
data YieldAgreementAt :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  DecEq key -> EffectState name key value world ->
  Maybe (IteratorStageOutcome name key value world error) ->
  Maybe (IteratorStageOutcome name key value world error) -> Type where
  GuardBothUndefined :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 keyEq : DecEq key} -> {0 probe : EffectState name key value world} ->
    YieldAgreementAt {error} keyEq probe Nothing Nothing
  GuardBothRaised :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 keyEq : DecEq key} -> {0 probe : EffectState name key value world} ->
    {0 left, right : error} -> (0 same : left = right) ->
    YieldAgreementAt keyEq probe (Just (IteratorRaised left)) (Just (IteratorRaised right))
  GuardBothYielded :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 keyEq : DecEq key} -> {0 probe, leftResult, rightResult : EffectState name key value world} ->
    {0 leftUndo, rightUndo : PartialEffectMap name key value world} ->
    {0 leftRest, rightRest : IteratorContinuation key value world error} ->
    (0 sameRest : leftRest = rightRest) ->
    (0 sameUndo : PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
      (leftUndo probe) (rightUndo probe)) ->
    YieldAgreementAt keyEq probe (Just (IteratorYielded leftResult leftUndo leftRest))
      (Just (IteratorYielded rightResult rightUndo rightRest))

||| Guard-local form of exact (18)–(19) and (55). Commutation is tested on
||| native execution squares, including a physically fired unload, not on
||| reassociating detached effect maps. The four edges are observations, not
||| an assertion that the reverse order is enabled. Orchestration uses the
||| checked rule at the current cut, never a historical generator reset.
public export
record GuardLegalIndependent {0 name, key, world, error : Type} {0 value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {0 initial, final : SystemState name key value world error}
  (source : Transitions initial final) where
  constructor MkGuardLegalIndependent
  0 guardMovesCommute :
    {0 cut, afterL, afterR, endLR, endRL : SystemState name key value world error} ->
    {0 left, right : Action name key value world error} -> {0 lTag, rTag : RuleTag} ->
    GuardLegalCut nameEq keyEq source cut -> Not (actionOwner left = actionOwner right) ->
    GuardLegalMove nameEq keyEq source left lTag cut afterL ->
    GuardLegalMove nameEq keyEq source right rTag afterL endLR ->
    GuardLegalMove nameEq keyEq source right rTag cut afterR ->
    GuardLegalMove nameEq keyEq source left lTag afterR endRL ->
    EffectStateRelated keyEq (projectEffectState @{nameEq} endLR) (projectEffectState @{nameEq} endRL)
  0 guardYieldsStable :
    {0 cut, moved, probe, advanced, advancedMoved : SystemState name key value world error} ->
    {0 foreign : Action name key value world error} -> {0 foreignTag, advanceTag : RuleTag} ->
    {0 actor : name} -> {0 component : Component key value world error} ->
    {0 view : View name (dependencies (componentDependencies component))} ->
    {0 step : StepEffect key value world error (dependencies (componentDependencies component))
      (componentProvisions component)} ->
    {0 rest : List (StepEffect key value world error (dependencies (componentDependencies component))
      (componentProvisions component))} ->
    GuardLegalCut nameEq keyEq source cut -> GuardLegalCut nameEq keyEq source probe ->
    Not (actor = actionOwner foreign) ->
    GuardLegalMove nameEq keyEq source foreign foreignTag cut moved ->
    GuardLegalMove nameEq keyEq source (LAdvance actor) advanceTag cut advanced ->
    GuardLegalMove nameEq keyEq source (LAdvance actor) advanceTag moved advancedMoved ->
    GuardLiveCursor nameEq actor component view step rest cut ->
    GuardLiveCursor nameEq actor component view step rest moved ->
    YieldAgreementAt keyEq (projectEffectState @{nameEq} probe)
      (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} moved))
      (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} cut))
