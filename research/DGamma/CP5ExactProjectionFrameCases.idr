module DGamma.CP5ExactProjectionFrameCases

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedGuards
import DGamma.CP5ExactProjectedOmit
import DGamma.CP5ExactProjectedProviders
import DGamma.CP5ExactProjectedRows
import DGamma.CP5ExactProjectedRules
import DGamma.CP5L3R51RetireProjection
import DGamma.CP5L3R56BeginProjection
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61ReadRaisedRow
import DGamma.CP5L3R63AdvanceSource
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 ExactKeepsHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> List name -> {afterState, final : SystemState name key value world error} ->
  Transitions afterState final -> Action name key value world error -> Type
ExactKeepsHead ne withdrawn rest (OInsert n _ _) = Not (Elem n withdrawn)
ExactKeepsHead ne withdrawn rest (ORetire n) = Not (Elem n withdrawn)
ExactKeepsHead ne withdrawn rest (ORemove n) = Not (Elem n withdrawn)
ExactKeepsHead ne withdrawn rest (LBegin n) = exactFinalMask ne rest n = True
ExactKeepsHead ne withdrawn rest (LAdvance n) = exactFinalMask ne rest n = True
ExactKeepsHead _ _ _ (LDivert _) = Void
ExactKeepsHead _ _ _ (LLeave _) = Void
ExactKeepsHead _ _ _ (LUnload _) = Void

||| Pure birth-classification fact from the original generation scan.
||| It says a retained child was issued in a final parent episode, not
||| that replaying that insertion or its descendants will succeed.
public export
0 ExactBirthScope : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> List name -> {before, final : SystemState name key value world error} ->
  Transitions before final -> Action name key value world error -> Type
ExactBirthScope ne withdrawn suffix (OInsert child (ChildOf parent) _) = Not (Elem child withdrawn) -> exactFinalMask ne suffix parent = True
ExactBirthScope _ _ _ _ = Unit

public export
data ExactFrameChoice : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (withdrawn : List name) -> {afterState, final : SystemState name key value world error} ->
  (rest : Transitions afterState final) -> (projected : SystemState name key value world error) ->
  Action name key value world error -> RuleTag -> Type where
  ExactFrameSkip : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {withdrawn : List name} -> {afterState, final, projected : SystemState name key value world error} ->
    {rest : Transitions afterState final} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    (0 omitted : Not (ExactKeepsHead ne withdrawn rest action)) -> ExactCutProjection ne withdrawn rest projected ->
    ExactFrameChoice ne ke protocol withdrawn rest projected action tag
  ExactFrameTake : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {withdrawn : List name} -> {afterState, final, projected : SystemState name key value world error} ->
    {rest : Transitions afterState final} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    (0 kept : ExactKeepsHead ne withdrawn rest action) ->
    (step : ExactPickedRule ne ke withdrawn rest projected action tag) ->
    (0 license : RegistrationStepProvenance protocol ne action projected) -> (0 safe : cursorSafeLabel action tag = True) ->
    (0 frame : EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut step))) ->
    ExactFrameChoice ne ke protocol withdrawn rest projected action tag

0 neutralAdvanceCode : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {before, afterState : SystemState name key value world error} ->
  (tag : RuleTag) -> (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} -> {view : View name (dependencies (componentDependencies component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (code : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading code undo view)) ->
  l3r60NeutralCheck (Fired {before} {afterState} ne ke (LAdvance actor) tag actual) = True -> Either (tag = LRaiseTag) (code = [])
neutralAdvanceCode _ _ _ _ _ [] _ _ = Right Refl
neutralAdvanceCode _ _ _ LRaiseTag _ (_ :: _) _ _ = Left Refl
neutralAdvanceCode _ _ _ LFinishTag _ (_ :: _) found neutral = void (uninhabited (trans (sym (rewrite found in Refl)) neutral))
neutralAdvanceCode _ _ _ LDivertTag _ (_ :: _) found neutral = void (uninhabited (trans (sym (rewrite found in Refl)) neutral))
neutralAdvanceCode _ _ _ OInsertTag _ (_ :: _) _ Refl impossible
neutralAdvanceCode _ _ _ ORetireTag _ (_ :: _) _ Refl impossible
neutralAdvanceCode _ _ _ ORemoveTag _ (_ :: _) _ Refl impossible
neutralAdvanceCode _ _ _ LIterTag _ (_ :: _) _ Refl impossible
neutralAdvanceCode _ _ _ LBeginTag _ (_ :: _) _ Refl impossible
neutralAdvanceCode _ _ _ LLeaveTag _ (_ :: _) _ Refl impossible
neutralAdvanceCode _ _ _ LUnloadTag _ (_ :: _) _ Refl impossible

0 raisedCannotBeFinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {before, afterState, final : SystemState name key value world error} ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (LRaiseTag, afterState)) ->
  {rest : Transitions afterState final} -> AlignedTransitions name key world error value ne ke rest ->
  Not (exactFinalMask ne rest actor = True)
raisedCannotBeFinal ne ke actor {before} {afterState} actual aligned live =
  case l3r63AdvanceSource ne ke actor before afterState LRaiseTag actual of
    (component ** parent ** bit ** table ** view ** [] ** undo ** at) => noEmptyRaise component parent bit table view undo at
    (component ** parent ** bit ** table ** view ** (step :: remaining) ** undo ** at) =>
      case l3r61ReadRaisedRow ne ke actor before afterState component parent bit table undo view step remaining at actual of
        (_ ** raised) => exactMaskNoUnloading actor aligned live (rewrite raised in Refl)
  where
    0 noEmptyRaise : (component : Component key value world error) -> (p : Parent name) -> (bit : Bool) ->
      (table : OwnedTable key value (componentProvisions component)) ->
      (view : View name (dependencies (componentDependencies component))) ->
      (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      lookupFiber @{ne} actor (registry before) = Just (MkFiber component p bit table (Reloading [] undo view)) -> Void
    noEmptyRaise component p bit table view undo at = inspect
      (targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component p bit table (Reloading [] undo view)) (registry before)) view) Refl
      where
        0 raw : applyAction @{ne} @{ke} (LAdvance actor) before = Just (LRaiseTag, afterState)
        raw = checkedActionProjects ne ke (LAdvance actor) before afterState LRaiseTag actual
        0 finishNotRaise : Not (LRaiseTag = LFinishTag)
        finishNotRaise Refl impossible

        0 divertNotRaise : Not (LRaiseTag = LDivertTag)
        divertNotRaise Refl impossible

        0 inspect : (flag : Bool) -> targetMatches @{ne} (targetFiber @{ne} @{ke}
          (MkFiber component p bit table (Reloading [] undo view)) (registry before)) view = flag -> Void
        inspect True hit = finishNotRaise (cong fst (justInjective (trans (sym raw)
          (the (applyAction @{ne} @{ke} (LAdvance actor) before = Just (LFinishTag, _)) (rewrite at in rewrite hit in Refl)))))
        inspect False miss = divertNotRaise (cong fst (justInjective (trans (sym raw)
          (the (applyAction @{ne} @{ke} (LAdvance actor) before = Just (LDivertTag, _)) (rewrite at in rewrite miss in Refl)))))

0 falseIfNotTrue : (flag : Bool) -> Not (flag = True) -> flag = False
falseIfNotTrue True deny = void (deny Refl)
falseIfNotTrue False _ = Refl

parameters {name, key, world, error : Type} {value : key -> Type}
           (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
           (withdrawn : List name)
           {before, afterState, final, projected : SystemState name key value world error}
           (rest : Transitions afterState final)
           (aligned : AlignedTransitions name key world error value ne ke rest)
           (valid : registryWellFormed @{ne} @{ke} before = True)
           (quietEnd : quiet @{ne} @{ke} final = True)
  0 SourceHead : (action : Action name key value world error) -> (tag : RuleTag) ->
    checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> Transitions before final
  SourceHead action tag fires = MoreTransitions (Fired {before} {afterState} ne ke action tag fires) rest

  0 omitOwnedFrame : (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 actual : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    ExactCutProjection ne withdrawn (SourceHead action tag actual) projected -> Elem (actionOwner action) withdrawn ->
    Not (ExactKeepsHead ne withdrawn rest action) -> ExactFrameChoice ne ke protocol withdrawn rest projected action tag
  omitOwnedFrame action tag actual frame omitted denied = ExactFrameSkip denied
    (exactAdvanceCutProjection ne ke action tag actual rest frame (\_, _ => Refl)
      (exactProjectionByLookups Refl (sym (exactOmittedLookup omitted (frame (actionOwner action))))
        (exactOmittedAtLookup (lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry afterState)) omitted)))

  0 omitLifecycleFrame : (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 actual : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    ExactCutProjection ne withdrawn (SourceHead action tag actual) projected -> isLifecycleAction action = True ->
    exactFinalMask ne rest (actionOwner action) = False -> Not (ExactKeepsHead ne withdrawn rest action) ->
    ExactFrameChoice ne ke protocol withdrawn rest projected action tag
  omitLifecycleFrame action tag actual frame kind transient denied = ExactFrameSkip denied
    (exactAdvanceCutProjection ne ke action tag actual rest frame (\_, _ => Refl)
      (exactOmitLifecycle ne ke action tag kind actual rest frame transient))

  0 insertLicense : (actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
    (0 actual : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) before = Just (tag, afterState)) ->
    ExactProjectedProviders ne ke withdrawn (SourceHead (OInsert actor parent component) tag actual) projected ->
    ExactBirthScope ne withdrawn (SourceHead (OInsert actor parent component) tag actual) (OInsert actor parent component) ->
    RegistrationStepDiscipline protocol ne (OInsert actor parent component) before rest -> Not (Elem actor withdrawn) ->
    (ExactParentSurvives withdrawn parent, RegistrationStepProvenance protocol ne (OInsert actor parent component) projected)
  insertLicense actor Root component tag actual frame () license _ = ((), license)
  insertLicense actor (ChildOf above) component tag actual frame scope (license, _) outside =
    let 0 survives = finalActiveRetained frame above
          (snd (exactMaskCertificate ne ke above (AlignedStep (OInsert actor (ChildOf above) component) tag actual rest aligned) (scope outside))) in
      (survives, fst (exactProjectedRegistration {suffix = SourceHead (OInsert actor (ChildOf above) component) tag actual} (providerShape frame) (scope outside) survives license))

  0 beginAtTag : (actor : name) -> (rule : RuleTag) ->
    (0 actual : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (rule, afterState)) ->
    ExactProjectedProviders ne ke withdrawn (SourceHead (LBegin actor) rule actual) projected ->
    exactFinalMask ne rest actor = True -> rule = LBeginTag -> ExactFrameChoice ne ke protocol withdrawn rest projected (LBegin actor) rule
  beginAtTag actor _ actual frame kept Refl =
    let 0 next = exactRebuildBegin ne ke actor (MkBeginStep actual) rest aligned kept quietEnd frame in
      ExactFrameTake kept next () Refl (l3r56BeginProjection ne ke actor (MkBeginStep (pickedChecked next)))

  0 knownTagSafe : (action : Action name key value world error) -> {rule, expected : RuleTag} ->
    rule = expected -> cursorSafeLabel action expected = True -> cursorSafeLabel action rule = True
  knownTagSafe action Refl safe = safe

  ||| Rebuild every frame case of the actual R61 plan. The ordinary rules
  ||| are checked at the projected cut and the omitted rules leave the
  ||| selected physical projection alone. Captured heads/unloads are
  ||| handled by the corresponding non-frame constructors of the plan.
  export
  0 exactProjectFrameHead : (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 actual : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    l3r60NeutralCheck (Fired {before} {afterState} ne ke action tag actual) = True ->
    ExactProjectedProviders ne ke withdrawn (MoreTransitions (Fired {before} {afterState} ne ke action tag actual) rest) projected ->
    ExactBirthScope ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke action tag actual) rest) action ->
    RegistrationStepDiscipline protocol ne action before rest -> ExactFrameChoice ne ke protocol withdrawn rest projected action tag
  exactProjectFrameHead (OInsert actor parent component) tag actual _ frame scope source = case isElem @{ne} actor withdrawn of
    Yes omitted => omitOwnedFrame (OInsert actor parent component) tag actual (providerShape frame) omitted (\kept => kept omitted)
    No kept => case insertLicense actor parent component tag actual frame scope source kept of
      (parentKept, license) => case exactRebuildInsert ne ke actor parent component tag actual rest (providerShape frame) kept parentKept (providerCutValid frame) of
        (next ** (tagOK, neutral)) => ExactFrameTake kept next license (knownTagSafe (OInsert actor parent component) tagOK Refl) neutral
  exactProjectFrameHead (ORetire actor) tag actual _ frame _ _ = case isElem @{ne} actor withdrawn of
    Yes omitted => omitOwnedFrame (ORetire actor) tag actual (providerShape frame) omitted (\kept => kept omitted)
    No kept => case exactRebuildRetire ne ke actor tag actual rest (providerShape frame) kept (providerCutValid frame) of
      (next ** tagOK) => ExactFrameTake kept next () (knownTagSafe (ORetire actor) tagOK Refl)
        (l3r51RetireProjection ne ke actor tag projected (pickedCut next) (pickedChecked next))
  exactProjectFrameHead (ORemove actor) tag actual _ frame _ _ = case isElem @{ne} actor withdrawn of
    Yes omitted => omitOwnedFrame (ORemove actor) tag actual (providerShape frame) omitted (\kept => kept omitted)
    No kept => case exactRebuildRemove ne ke actor tag actual rest (providerShape frame) kept (providerCutValid frame) of
      (next ** (tagOK, neutral)) => ExactFrameTake kept next () (knownTagSafe (ORemove actor) tagOK Refl) neutral
  exactProjectFrameHead (LBegin actor) tag actual _ frame _ _ = case decEq (exactFinalMask ne rest actor) True of
    No dropped => omitLifecycleFrame (LBegin actor) tag actual (providerShape frame) Refl
      (falseIfNotTrue (exactFinalMask ne rest actor) dropped) dropped
    Yes kept => case lBeginBoundary ne ke actor before afterState tag actual of
      (tagOK, _, _) => beginAtTag actor tag actual frame kept tagOK
  exactProjectFrameHead (LAdvance actor) tag actual neutral frame _ _ = case decEq (exactFinalMask ne rest actor) True of
    No dropped => omitLifecycleFrame (LAdvance actor) tag actual (providerShape frame) Refl
      (falseIfNotTrue (exactFinalMask ne rest actor) dropped) dropped
    Yes kept => case l3r63AdvanceSource ne ke actor before afterState tag actual of
      (component ** parent ** bit ** table ** view ** code ** undo ** at) => case neutralAdvanceCode ne ke actor tag actual code at neutral of
        Left tagOK => void (raisedCannotBeFinal ne ke actor
          (trans actual (cong (\rule => Just (rule, afterState)) tagOK)) aligned kept)
        Right empty => case exactRebuildEmptyFinish ne ke actor tag actual rest aligned kept valid quietEnd frame
          (replace {p = \program => lookupFiber @{ne} actor (registry before) = Just
            (MkFiber component parent bit table (Reloading program undo view))} empty at) of
          (next ** (tagOK, unchanged)) => ExactFrameTake kept next () (knownTagSafe (LAdvance actor) tagOK Refl) unchanged
  exactProjectFrameHead (LDivert actor) tag actual _ frame _ _ = omitLifecycleFrame (LDivert actor) tag actual (providerShape frame) Refl
    (exactMaskAfterDivert ne ke actor tag (checkedActionProjects ne ke (LDivert actor) before afterState tag actual) aligned) id
  exactProjectFrameHead (LLeave actor) tag actual _ frame _ _ = omitLifecycleFrame (LLeave actor) tag actual (providerShape frame) Refl
    (exactMaskAfterLeave ne ke actor tag (checkedActionProjects ne ke (LLeave actor) before afterState tag actual) aligned) id
  exactProjectFrameHead (LUnload _) _ _ Refl _ _ _ impossible
