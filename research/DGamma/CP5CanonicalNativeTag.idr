module DGamma.CP5CanonicalNativeTag

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22StateAtSplit
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native catalogue premises can witness only one tag at a reached parent
||| cursor. A component may occur at several tags, but the current nonempty
||| program suffix has only one actual head.
export
0 nativeYieldTagUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {parent : name} ->
  {componentL, componentR : Component key value world error} -> {cut : SystemState name key value world error} ->
  (left : ParentRegistrationYield protocol ne parent componentL cut) ->
  (right : ParentRegistrationYield protocol ne parent componentR cut) -> yieldTag left = yieldTag right
nativeYieldTagUnique {name} {key} {world} {error} {value}
  (MkParentRegistrationYield fiberL foundL stepL restL undoL viewL cursorL memberL rankPL rankCL rankedPL rankedCL tagL exactL catalogL)
  (MkParentRegistrationYield fiberR foundR stepR restR undoR viewR cursorR memberR rankPR rankCR rankedPR rankedCR tagR exactR catalogR) =
  compareFiber fiberR stepR restR undoR viewR cursorR exactR (justInjective (trans (sym foundL) foundR))
  where
    0 compareFiber : (fiber : Fiber name key value world error) ->
      (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber))) ->
      (rest : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber)))) ->
      (undo : LocalState key value world (componentProvisions (fiberComponent fiber)) -> LocalState key value world (componentProvisions (fiberComponent fiber))) ->
      (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) -> fiberLifecycle fiber = Reloading (step :: rest) undo view ->
      registrationYieldTag step = Just tagR -> fiberL = fiber -> tagL = tagR
    compareFiber _ step rest undo view cursor exact Refl = compareSuffix step rest undo view (trans (sym cursorL) cursor) exact
      where
        0 compareSuffix : (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiberL))) (componentProvisions (fiberComponent fiberL))) ->
          (rest : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiberL))) (componentProvisions (fiberComponent fiberL)))) ->
          (undo : LocalState key value world (componentProvisions (fiberComponent fiberL)) -> LocalState key value world (componentProvisions (fiberComponent fiberL))) ->
          (view : View name (dependencies (componentDependencies (fiberComponent fiberL)))) ->
          Reloading (stepL :: restL) undoL viewL = Reloading (step :: rest) undo view -> registrationYieldTag step = Just tagR -> tagL = tagR
        compareSuffix _ _ _ _ Refl exact = justInjective (trans (sym exactL) exact)

export
0 nativeLocatedBirthStateAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component trace) ->
  l3r22StateAt (registrationOrdinal birth) trace = Just (registrationBefore birth)
nativeLocatedBirthStateAt {trace} (MkLocatedGeneratedRegistration before afterState prior edge rest action split) =
  replace {p = \tape => l3r22StateAt (transitionCount prior) tape = Just before} split
    (l3r22StateAtSplit prior (MoreTransitions edge rest))

||| Two located births of one fresh raw name in the *same* native tape read
||| the exact same source cut, including after the computed Lemma-72 deletion.
export
0 nativeBirthCutUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  UniqueRawNameInsertions name key world error value ne ke trace -> {child, parentL, parentR : name} ->
  {componentL, componentR : Component key value world error} ->
  (a : LocatedGeneratedRegistration child parentL componentL trace) ->
  (b : LocatedGeneratedRegistration child parentR componentR trace) -> registrationBefore a = registrationBefore b
nativeBirthCutUnique {trace} unique {child} {parentL} {parentR} {componentL} {componentR} a b =
  justInjective (trans (sym (nativeLocatedBirthStateAt a)) (trans (cong (\site => l3r22StateAt site trace)
    (uniqueInsertionPosition unique child (ChildOf parentL) (ChildOf parentR) componentL componentR
      (generatedRegistrationActionOccurrence a) (generatedRegistrationActionOccurrence b))) (nativeLocatedBirthStateAt b)))
