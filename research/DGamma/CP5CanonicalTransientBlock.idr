module DGamma.CP5CanonicalTransientBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5ConfluenceRankObservationSpike
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total

private
reloadFlag : Maybe (Fiber name key value world error) -> Bool
reloadFlag Nothing = False
reloadFlag (Just fiber) = case fiberLifecycle fiber of
  Reloading _ _ _ => True
  _ => False

private
0 readReloading : (nameEq : DecEq name) -> (selected : name) ->
  (state : SystemState name key value world error) ->
  (observed : Maybe (Fiber name key value world error)) ->
  lookupFiber @{nameEq} selected (registry state) = observed ->
  reloadingAt @{nameEq} selected state = reloadFlag observed
readReloading nameEq selected state Nothing found = rewrite found in Refl
readReloading nameEq selected state (Just (MkFiber _ _ _ _ (Inactive _))) found = rewrite found in Refl
readReloading nameEq selected state (Just (MkFiber _ _ _ _ (Reloading _ _ _))) found = rewrite found in Refl
readReloading nameEq selected state (Just (MkFiber _ _ _ _ (Active _ _))) found = rewrite found in Refl
readReloading nameEq selected state (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = rewrite found in Refl

private
0 ownInsertFrame : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (OInsert selected parent component) before = Just (tag, after) ->
  reloadingAt @{nameEq} selected before = reloadingAt @{nameEq} selected after
ownInsertFrame nameEq keyEq selected parent component (MkSystemState ambient source) after tag ran
  with (parentPresent @{nameEq} parent source &&
    provisionsDisjointFrom @{keyEq} (componentProvisions component) (registryFibers source))
  ownInsertFrame nameEq keyEq selected parent component (MkSystemState ambient source) after tag ran | False =
    void (nothingIsNotJust ran)
  ownInsertFrame nameEq keyEq selected parent component (MkSystemState ambient source) after tag ran | True
    with (setFresh @{nameEq} selected (freshFiber component parent) source) proof fired
    ownInsertFrame nameEq keyEq selected parent component (MkSystemState ambient source) after tag ran | True | Nothing =
      void (nothingIsNotJust ran)
    ownInsertFrame nameEq keyEq selected parent component (MkSystemState ambient source) after tag ran | True | Just added =
      case justInjective ran of
        Refl => rewrite setFreshAbsent nameEq selected (freshFiber component parent) source added fired in
          rewrite setFreshAfter nameEq selected (freshFiber component parent) source added fired in
          rewrite lookupInserted @{nameEq} selected (freshFiber component parent) source
            (setFreshAbsent nameEq selected (freshFiber component parent) source added fired) in Refl

private
0 ownRetireFrame : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (ORetire selected) before = Just (tag, after) ->
  reloadingAt @{nameEq} selected before = reloadingAt @{nameEq} selected after
ownRetireFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran
  with (lookupFiber @{nameEq} selected source) proof found
  ownRetireFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran | Nothing =
    void (nothingIsNotJust ran)
  ownRetireFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran | Just fiber =
    case justInjective ran of
      Refl => trans (unfoldFiber fiber) (trans (same fiber) (sym
        (readReloading nameEq selected _ _ (changed source fiber found))))
  where
    0 changed : (source : Registry name key value world error) ->
      (fiber : Fiber name key value world error) ->
      lookupFiber @{nameEq} selected source = Just fiber ->
      lookupFiber @{nameEq} selected (replaceBinding @{nameEq} selected (retireFiber fiber) source) = Just (retireFiber fiber)
    changed (MkCoeffectContext entries _) fiber found = lookupReplaceEntries @{nameEq} selected fiber (retireFiber fiber) entries found

    0 unfoldFiber : (fiber : Fiber name key value world error) ->
      (case fiberLifecycle fiber of Reloading _ _ _ => True; _ => False) = reloadFlag (Just fiber)
    unfoldFiber (MkFiber _ _ _ _ (Inactive _)) = Refl
    unfoldFiber (MkFiber _ _ _ _ (Reloading _ _ _)) = Refl
    unfoldFiber (MkFiber _ _ _ _ (Active _ _)) = Refl
    unfoldFiber (MkFiber _ _ _ _ (Unloading _ _ _)) = Refl

    0 same : (fiber : Fiber name key value world error) ->
      reloadFlag (Just fiber) = reloadFlag (Just (retireFiber fiber))
    same (MkFiber _ _ _ _ (Inactive _)) = Refl
    same (MkFiber _ _ _ _ (Reloading _ _ _)) = Refl
    same (MkFiber _ _ _ _ (Active _ _)) = Refl
    same (MkFiber _ _ _ _ (Unloading _ _ _)) = Refl

private
0 inactiveNotReloading : (fiber : Fiber name key value world error) ->
  isInactive (fiberLifecycle fiber) = True ->
  (case fiberLifecycle fiber of Reloading _ _ _ => True; _ => False) = False
inactiveNotReloading (MkFiber _ _ _ _ (Inactive _)) _ = Refl
inactiveNotReloading (MkFiber _ _ _ _ (Reloading _ _ _)) Refl impossible
inactiveNotReloading (MkFiber _ _ _ _ (Active _ _)) Refl impossible
inactiveNotReloading (MkFiber _ _ _ _ (Unloading _ _ _)) Refl impossible

private
0 notFound : (nameEq : DecEq name) -> (selected : name) -> (entries : List (Binding name (FiberAt name key value world error))) ->
  Not (Elem selected (bindingKeys entries)) -> lookupEntries @{nameEq} selected entries = Nothing
notFound nameEq selected [] _ = Refl
notFound nameEq selected (Bind this _ :: rest) absent with (decEq @{nameEq} selected this)
  notFound nameEq selected (Bind selected _ :: rest) absent | Yes Refl = void (absent Here)
  notFound nameEq selected (Bind this _ :: rest) absent | No _ = notFound nameEq selected rest (absent . There)

private
0 gone : {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) -> (selected : name) -> (source : Registry name key value world error) ->
  lookupFiber {key} {value} {world} {error} @{nameEq} selected (deleteBinding @{nameEq} selected source) = Nothing
gone nameEq selected (MkCoeffectContext entries unique) = notFound nameEq selected (deleteEntries @{nameEq} selected entries)
  (deletedKeyNotElem @{nameEq} selected entries unique)

private
0 ownRemoveFrame : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (ORemove selected) before = Just (tag, after) ->
  reloadingAt @{nameEq} selected before = reloadingAt @{nameEq} selected after
ownRemoveFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran
  with (lookupFiber @{nameEq} selected source) proof found
  ownRemoveFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran | Nothing =
    void (nothingIsNotJust ran)
  ownRemoveFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran | Just fiber
    with (retired fiber && isInactive (fiberLifecycle fiber) && not (hasChild @{nameEq} selected source)) proof removable
    ownRemoveFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran | Just fiber | False =
      void (nothingIsNotJust ran)
    ownRemoveFrame nameEq keyEq selected (MkSystemState ambient source) after tag ran | Just fiber | True =
      case justInjective ran of
        Refl => trans (inactiveNotReloading fiber (boolAndLeft (isInactive (fiberLifecycle fiber))
          (not (hasChild @{nameEq} selected source)) (boolAndRight (retired fiber) _ removable)))
          (sym (readReloading nameEq selected _ Nothing (gone nameEq selected source)))

private
0 ownNonLifecycleFrame : (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (action : Action name key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} action before = Just (tag, after) ->
  Not (isLifecycleAction action = True) ->
  reloadingAt @{nameEq} (actionOwner action) before = reloadingAt @{nameEq} (actionOwner action) after
ownNonLifecycleFrame nameEq keyEq (OInsert n p c) before after tag ran _ = ownInsertFrame nameEq keyEq n p c before after tag ran
ownNonLifecycleFrame nameEq keyEq (ORetire n) before after tag ran _ = ownRetireFrame nameEq keyEq n before after tag ran
ownNonLifecycleFrame nameEq keyEq (ORemove n) before after tag ran _ = ownRemoveFrame nameEq keyEq n before after tag ran
ownNonLifecycleFrame _ _ (LBegin _) _ _ _ _ absent = void (absent Refl)
ownNonLifecycleFrame _ _ (LAdvance _) _ _ _ _ absent = void (absent Refl)
ownNonLifecycleFrame _ _ (LDivert _) _ _ _ _ absent = void (absent Refl)
ownNonLifecycleFrame _ _ (LLeave _) _ _ _ _ absent = void (absent Refl)
ownNonLifecycleFrame _ _ (LUnload _) _ _ _ _ absent = void (absent Refl)

private
0 nonLifecycleReloadingFrame : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (action : Action name key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} action before = Just (tag, after) ->
  (isLifecycleAction action = True -> Not (actionOwner action = selected)) ->
  reloadingAt @{nameEq} selected before = reloadingAt @{nameEq} selected after
nonLifecycleReloadingFrame nameEq keyEq selected action before after tag ran reject
  with (decEq @{nameEq} selected (actionOwner action))
  nonLifecycleReloadingFrame nameEq keyEq selected action before after tag ran reject | Yes same =
    replace {p = \n => reloadingAt @{nameEq} n before = reloadingAt @{nameEq} n after}
      (sym same) (ownNonLifecycleFrame nameEq keyEq action before after tag ran (\life => reject life (sym same)))
  nonLifecycleReloadingFrame nameEq keyEq selected action before after tag ran reject | No distinct =
    let authorFrame = systemLocalUpdateForeign nameEq selected (actionOwner action) distinct before after
          (applyActionLocalUpdate nameEq keyEq action before after tag ran)
    in trans (readReloading nameEq selected before _ Refl)
      (sym (readReloading nameEq selected after _ authorFrame))

private
data Uniform : (bit : Bool) -> List Bool -> Type where
  UniformEnd : Uniform bit []
  UniformStep : Uniform bit rest -> Uniform bit (bit :: rest)

private
0 uniformAppend : (xs, ys : List Bool) -> Uniform bit xs -> Uniform bit ys -> Uniform bit (xs ++ ys)
uniformAppend [] ys UniformEnd yr = yr
uniformAppend (bit :: rest) ys (UniformStep xr) yr = UniformStep (uniformAppend rest ys xr yr)

private
0 reloadingAtYield : (nameEq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (state : SystemState name key value world error) -> (parent : name) ->
  (component : Component key value world error) ->
  ParentRegistrationYield protocol nameEq parent component state -> reloadingAt @{nameEq} parent state = True
reloadingAtYield nameEq protocol state parent component evidence =
  rewrite parentFoundAtYield evidence in rewrite parentAtYield evidence in Refl

private
0 flankHead : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  (protocol : RegistrationProtocol key value world error) -> (state : SystemState name key value world error) ->
  (action : Action name key value world error) ->
  reloadingAt @{nameEq} selected state = False -> RegistrationStepProvenance protocol nameEq action state ->
  Uniform True (keyedLabel keyEq shared (birthRole nameEq selected) action)
flankHead nameEq keyEq selected shared protocol state (OInsert n Root c) stopped provenance
  with (elemDec @{keyEq} shared (dependencies (componentProvisions c)))
  flankHead nameEq keyEq selected shared protocol state (OInsert n Root c) stopped provenance | True = UniformStep UniformEnd
  flankHead nameEq keyEq selected shared protocol state (OInsert n Root c) stopped provenance | False = UniformEnd
flankHead nameEq keyEq selected shared protocol state (OInsert n (ChildOf parent) c) stopped provenance
  with (elemDec @{keyEq} shared (dependencies (componentProvisions c)))
  flankHead nameEq keyEq selected shared protocol state (OInsert n (ChildOf parent) c) stopped provenance | False = UniformEnd
  flankHead nameEq keyEq selected shared protocol state (OInsert n (ChildOf parent) c) stopped provenance | True =
    exclude (decEq @{nameEq} selected parent) Refl
  where
    0 exclude : (d : Dec (selected = parent)) -> decEq @{nameEq} selected parent = d ->
      Uniform True (birthRole nameEq selected n (ChildOf parent))
    exclude (Yes same) _ = void (absurd (trans (sym stopped) (replace
      {p = \n => reloadingAt @{nameEq} n state = True}
      (sym same) (reloadingAtYield nameEq protocol state parent c provenance))))
    exclude (No _) seen = rewrite seen in UniformEnd
flankHead _ _ _ _ _ _ (ORetire _) _ _ = UniformEnd
flankHead _ _ _ _ _ _ (ORemove _) _ _ = UniformEnd
flankHead _ _ _ _ _ _ (LBegin _) _ _ = UniformEnd
flankHead _ _ _ _ _ _ (LAdvance _) _ _ = UniformEnd
flankHead _ _ _ _ _ _ (LDivert _) _ _ = UniformEnd
flankHead _ _ _ _ _ _ (LLeave _) _ _ = UniformEnd
flankHead _ _ _ _ _ _ (LUnload _) _ _ = UniformEnd

private
0 owner : (step : Transition first middle) -> transitionActor step = actionOwner (transitionAction step)
owner (Fired _ _ (OInsert _ _ _) _ _) = Refl
owner (Fired _ _ (ORetire _) _ _) = Refl
owner (Fired _ _ (ORemove _) _ _) = Refl
owner (Fired _ _ (LBegin _) _ _) = Refl
owner (Fired _ _ (LAdvance _) _ _) = Refl
owner (Fired _ _ (LDivert _) _ _) = Refl
owner (Fired _ _ (LLeave _) _ _) = Refl
owner (Fired _ _ (LUnload _) _ _) = Refl

private
0 flankRoles : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (trace : Transitions first lastState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  RegistrationProvenance protocol nameEq trace -> NoLifecycleBy selected trace ->
  (reloadingAt @{nameEq} selected first = reloadingAt @{nameEq} selected lastState,
    reloadingAt @{nameEq} selected first = False -> Uniform True (birthRoles nameEq keyEq selected shared trace))
flankRoles _ _ _ _ _ NoTransitions AlignedEnd RegistrationProvenanceEnd NoLifecycleByEnd = (Refl, \_ => UniformEnd)
flankRoles nameEq keyEq selected shared protocol (MoreTransitions {first} {middle} (Fired nameEq keyEq action tag ran) rest)
  (AlignedStep action tag ran rest aligned) (RegistrationProvenanceStep _ _ birth prov) (NoLifecycleByStep _ _ rejects noLife) =
    case flankRoles nameEq keyEq selected shared protocol rest aligned prov noLife of
      (frame, roots) => (trans same frame, \stopped =>
        uniformAppend _ _ (flankHead nameEq keyEq selected shared protocol first action stopped birth)
          (roots (trans (sym same) stopped)))
  where
    0 same : reloadingAt @{nameEq} selected first = reloadingAt @{nameEq} selected middle
    same = nonLifecycleReloadingFrame nameEq keyEq selected action first middle tag
      (checkedActionProjects nameEq keyEq action first middle tag ran)
      (\life, sameOwner => rejects life (trans (owner (Fired nameEq keyEq action tag ran)) sameOwner))

private
0 lifeHasNoRole : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  (action : Action name key value world error) -> isLifecycleAction action = True ->
  keyedLabel keyEq shared (birthRole nameEq selected) action = []
lifeHasNoRole _ _ _ _ (OInsert _ _ _) Refl impossible
lifeHasNoRole _ _ _ _ (ORetire _) Refl impossible
lifeHasNoRole _ _ _ _ (ORemove _) Refl impossible
lifeHasNoRole _ _ _ _ (LBegin _) _ = Refl
lifeHasNoRole _ _ _ _ (LAdvance _) _ = Refl
lifeHasNoRole _ _ _ _ (LDivert _) _ = Refl
lifeHasNoRole _ _ _ _ (LLeave _) _ = Refl
lifeHasNoRole _ _ _ _ (LUnload _) _ = Refl

private
0 childRole : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, child : name) -> (shared : key) ->
  (component : Component key value world error) ->
  Uniform False (keyedLabel keyEq shared (birthRole nameEq selected) (OInsert child (ChildOf selected) component))
childRole nameEq keyEq selected child shared component
  with (elemDec @{keyEq} shared (dependencies (componentProvisions component)))
  childRole nameEq keyEq selected child shared component | False = UniformEnd
  childRole nameEq keyEq selected child shared component | True = own (decEq @{nameEq} selected selected) Refl
  where
    0 own : (choice : Dec (selected = selected)) -> decEq @{nameEq} selected selected = choice ->
      Uniform False (birthRole nameEq selected child (ChildOf selected))
    own (Yes _) chosen = rewrite chosen in UniformStep UniformEnd
    own (No reject) _ = void (reject Refl)

private
0 coreRoles : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  (trace : Transitions {name} {key} {value} {world} {error} first lastState) -> ActorLifecycleCore nameEq selected trace ->
  Uniform False (birthRoles nameEq keyEq selected shared trace)
coreRoles _ _ _ _ _ CoreLifecycleEnd = UniformEnd
coreRoles nameEq keyEq selected shared _ (CoreLifecycleStep step rest life _ core) =
  rewrite lifeHasNoRole nameEq keyEq selected shared (transitionAction step) life in coreRoles nameEq keyEq selected shared rest core
coreRoles nameEq keyEq selected shared _ (CoreYieldedRegistrationStep {child} {component} step rest label core) =
  rewrite label in uniformAppend _ _ (childRole nameEq keyEq selected child shared component)
    (coreRoles nameEq keyEq selected shared rest core)
coreRoles nameEq keyEq selected shared _ (CoreChildRetireStep step rest _ _ _ _ label core) =
  rewrite label in coreRoles nameEq keyEq selected shared rest core
coreRoles nameEq keyEq selected shared _ (CoreChildRemoveStep step rest _ _ _ _ label core) =
  rewrite label in coreRoles nameEq keyEq selected shared rest core

private
0 rootRole : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, root : name) -> (shared : key) ->
  (component : Component key value world error) ->
  Uniform True (keyedLabel keyEq shared (birthRole nameEq selected) (OInsert root Root component))
rootRole nameEq keyEq selected root shared component
  with (elemDec @{keyEq} shared (dependencies (componentProvisions component)))
  rootRole nameEq keyEq selected root shared component | False = UniformEnd
  rootRole nameEq keyEq selected root shared component | True = UniformStep UniformEnd

private
0 bundleRoles : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  {core : Transitions {name} {key} {value} {world} {error} first afterCore} ->
  (trace : Transitions bundleStart lastState) -> OrderedForcedRootBundle nameEq selected core prior trace ->
  Uniform True (birthRoles nameEq keyEq selected shared trace)
bundleRoles _ _ _ _ _ ForcedBundleEnd = UniformEnd
bundleRoles nameEq keyEq selected shared _ (ForcedBundleInsert root component step rest label _ tail) =
  rewrite label in uniformAppend _ _ (rootRole nameEq keyEq selected root shared component)
    (bundleRoles nameEq keyEq selected shared rest tail)
bundleRoles nameEq keyEq selected shared _ (ForcedBundleRetire _ _ step rest _ _ _ label tail) =
  rewrite label in bundleRoles nameEq keyEq selected shared rest tail
bundleRoles nameEq keyEq selected shared _ (ForcedBundleRemove _ _ step rest _ _ _ label tail) =
  rewrite label in bundleRoles nameEq keyEq selected shared rest tail

private
0 splitBodyRoles : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  (body : Transitions {name} {key} {value} {world} {error} openingState blockLast) ->
  ActorLifecycleOnly nameEq selected body ->
  (children : List Bool ** roots : List Bool ** (Uniform False children, Uniform True roots,
    birthRoles nameEq keyEq selected shared body = children ++ roots))
splitBodyRoles nameEq keyEq selected shared _ (ActorWithoutForcedRoots core grammar) =
  (_ ** [] ** (coreRoles nameEq keyEq selected shared core grammar, UniformEnd, sym (appendNilRightNeutral _)))
splitBodyRoles nameEq keyEq selected shared _ (ActorWithForcedRoots core grammar bundle forced) =
  (_ ** _ ** (coreRoles nameEq keyEq selected shared core grammar, bundleRoles nameEq keyEq selected shared bundle forced,
    keyedLabelAppend keyEq shared (birthRole nameEq selected) core bundle))

private
0 splitProvenance : (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (prior : Transitions first cut) -> (suffix : Transitions cut lastState) ->
  RegistrationProvenance protocol nameEq (appendTransitions prior suffix) ->
  (RegistrationProvenance protocol nameEq prior, RegistrationProvenance protocol nameEq suffix)
splitProvenance _ _ NoTransitions suffix all = (RegistrationProvenanceEnd, all)
splitProvenance protocol nameEq (MoreTransitions step rest) suffix (RegistrationProvenanceStep step _ birth next) =
  case splitProvenance protocol nameEq rest suffix next of
    (prior, later) => (RegistrationProvenanceStep step rest birth prior, later)

private
0 activeNotReloading : (nameEq : DecEq name) -> (selected : name) ->
  (state : SystemState name key value world error) ->
  supportedActiveAt @{nameEq} selected state = True -> reloadingAt @{nameEq} selected state = False
activeNotReloading nameEq selected state active
  with (lookupFiber @{nameEq} selected (registry state))
  activeNotReloading nameEq selected state Refl | Nothing impossible
  activeNotReloading nameEq selected state active | Just (MkFiber _ _ _ _ (Active _ _)) = Refl
  activeNotReloading nameEq selected state Refl | Just (MkFiber _ _ _ _ (Reloading _ _ _)) impossible
  activeNotReloading nameEq selected state Refl | Just (MkFiber _ _ _ _ (Inactive _)) impossible
  activeNotReloading nameEq selected state Refl | Just (MkFiber _ _ _ _ (Unloading _ _ _)) impossible

private
0 rejectSeparated : (prior, children, later : List Bool) ->
  Uniform True prior -> Uniform False children -> Uniform True later ->
  Not (prior ++ (children ++ later) = [False, True, False])
rejectSeparated (True :: _) _ _ (UniformStep _) _ _ Refl impossible
rejectSeparated [] [] later UniformEnd UniformEnd roots exact =
  rejectRootHead (replace {p = Uniform True} exact roots)
  where
    0 rejectRootHead : Uniform True [False, True, False] -> Void
    rejectRootHead (UniformStep _) impossible
rejectSeparated [] [False] later UniformEnd (UniformStep UniformEnd) roots exact =
  rejectSecond (replace {p = Uniform True} (cong (drop 1) exact) roots)
  where
    0 rejectSecond : Uniform True [True, False] -> Void
    rejectSecond (UniformStep (UniformStep _)) impossible
rejectSeparated [] (False :: False :: _) _ UniformEnd (UniformStep (UniformStep _)) _ Refl impossible

||| Native block geometry cannot enclose a transient root reservation between
||| two registration yields of the same selected actor. The flanks have no
||| lifecycle of that actor; their initial/terminal non-reloading states rule
||| out a licensed yield there. The core has no roots and its attached bundle
||| has no yields (Defs. 47 and 67, Lemma 71, Thm. 73(1)).
export
0 blockRejectsTransientKey : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) -> (shared : key) ->
  (protocol : RegistrationProtocol key value world error) -> (global : Transitions initial lastState) ->
  AlignedTransitions name key world error value nameEq keyEq global ->
  RegistrationProvenance protocol nameEq global -> reloadingAt @{nameEq} selected initial = False ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected global ->
  Not (birthRoles nameEq keyEq selected shared global = [False, True, False])
blockRejectsTransientKey nameEq keyEq selected shared protocol global aligned prov initialStopped
  (MkLocatedOpenEpisodeBlock _ _ _ before openingStep body _ grammar after noBefore noAfter active exact) marker =
    case alignedAppendSplit before (MoreTransitions (beginTransition openingStep) (appendTransitions body after))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym exact) aligned) of
      (alignedBefore, AlignedStep _ _ _ _ alignedRest) =>
        case splitProvenance protocol nameEq before (MoreTransitions (beginTransition openingStep) (appendTransitions body after))
          (replace {p = RegistrationProvenance protocol nameEq} (sym exact) prov) of
          (provBefore, RegistrationProvenanceStep _ _ _ provRest) =>
            case flankRoles nameEq keyEq selected shared protocol before alignedBefore provBefore noBefore of
              (_, rootsBefore) => case flankRoles nameEq keyEq selected shared protocol after
                (snd (alignedAppendSplit body after alignedRest))
                (snd (splitProvenance protocol nameEq body after provRest)) noAfter of
                (frame, rootsAfter) => case splitBodyRoles nameEq keyEq selected shared body grammar of
                  (children ** roots ** (childOnly, bundleOnly, split)) =>
                    rejectSeparated (observe before) children (roots ++ observe after)
                      (rootsBefore initialStopped) childOnly
                      (uniformAppend roots (observe after) bundleOnly
                        (rootsAfter (trans frame (activeNotReloading nameEq selected _ active))))
                      (trans (sym (trans (whole exact)
                        (trans (cong (observe before ++) (cong (++ observe after) split))
                          (cong (observe before ++) (sym (appendAssociative children roots (observe after))))))) marker)
  where
    0 observe : {first, end : SystemState name key value world error} -> Transitions first end -> List Bool
    observe = birthRoles nameEq keyEq selected shared

    0 whole : appendTransitions before (MoreTransitions (beginTransition openingStep) (appendTransitions body after)) = global ->
      observe global = observe before ++ (observe body ++ observe after)
    whole decomp = trans (cong observe (sym decomp))
      (trans (keyedLabelAppend keyEq shared (birthRole nameEq selected) before
         (MoreTransitions (beginTransition openingStep) (appendTransitions body after)))
        (cong (observe before ++) (keyedLabelAppend keyEq shared (birthRole nameEq selected) body after)))
