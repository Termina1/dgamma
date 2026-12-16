module DGamma.CP5CanonicalReducedControlClasses

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalControlSites
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalKnownControl
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

private
0 rootNotControl : {name : Type} -> (kind : Bool) -> (actor : name) -> Not (rootClass = controlClass kind actor)
rootNotControl False actor same = zeroNotTwo (cong fst same)
  where
    0 zeroNotTwo : Not (the Nat 0 = 2)
    zeroNotTwo Refl impossible
rootNotControl True actor same = zeroNotThree (cong fst same)
  where
    0 zeroNotThree : Not (the Nat 0 = 3)
    zeroNotThree Refl impossible

private
0 birthNotControl : {name : Type} -> (kind : Bool) -> (actor, child : name) -> Not (birthClass child = controlClass kind actor)
birthNotControl False actor child same = oneNotTwo (cong fst same)
  where
    0 oneNotTwo : Not (the Nat 1 = 2)
    oneNotTwo Refl impossible
birthNotControl True actor child same = oneNotThree (cong fst same)
  where
    0 oneNotThree : Not (the Nat 1 = 3)
    oneNotThree Refl impossible

private
0 lifeNotControl : {name : Type} -> (kind : Bool) -> (actor, owner : name) -> Not (activationClass owner = controlClass kind actor)
lifeNotControl False actor owner same = fourNotTwo (cong fst same)
  where
    0 fourNotTwo : Not (the Nat 4 = 2)
    fourNotTwo Refl impossible
lifeNotControl True actor owner same = fourNotThree (cong fst same)
  where
    0 fourNotThree : Not (the Nat 4 = 3)
    fourNotThree Refl impossible

private
0 retireNotRemoveClass : {name : Type} -> (a, b : name) -> Not (controlClass False a = controlClass True b)
retireNotRemoveClass a b same = twoNotThree (cong fst same)
  where
    0 twoNotThree : Not (the Nat 2 = 3)
    twoNotThree Refl impossible

private
0 controlLabelFromClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (kind : Bool) -> (actor : name) ->
  (action : Action name key value world error) -> classifyNative ne cut action = controlClass kind actor ->
  action = generatedOrchestrationAction name key world error value kind actor
controlLabelFromClass ne cut kind actor (OInsert _ Root _) exact = void (rootNotControl kind actor exact)
controlLabelFromClass ne cut kind actor (OInsert child (ChildOf _) _) exact = void (birthNotControl kind actor child exact)
controlLabelFromClass ne cut kind actor (LBegin owner) exact = void (lifeNotControl kind actor owner exact)
controlLabelFromClass ne cut kind actor (LAdvance owner) exact = void (lifeNotControl kind actor owner exact)
controlLabelFromClass ne cut kind actor (LDivert owner) exact = void (lifeNotControl kind actor owner exact)
controlLabelFromClass ne cut kind actor (LLeave owner) exact = void (lifeNotControl kind actor owner exact)
controlLabelFromClass ne cut kind actor (LUnload owner) exact = void (lifeNotControl kind actor owner exact)
controlLabelFromClass {name} {key} {world} {error} {value} ne cut kind actor (ORetire other) exact =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORetire other))) Refl exact kind Refl
  where
    0 inspect : (root : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORetire other)) = root ->
      classifyNative ne cut (the (Action name key value world error) (ORetire other)) = controlClass kind actor ->
      (wanted : Bool) -> kind = wanted -> ORetire other = generatedOrchestrationAction name key world error value wanted actor
    inspect True root same wanted _ = void (rootNotControl kind actor (trans (sym (rewrite root in Refl)) same))
    inspect False root same False wanted = cong ORetire (justInjective (cong snd
      (trans (sym (rewrite root in Refl)) (trans same (cong (\k => controlClass k actor) wanted)))))
    inspect False root same True wanted = void (retireNotRemoveClass other actor
      (trans (sym (rewrite root in Refl)) (trans same (cong (\k => controlClass k actor) wanted))))
controlLabelFromClass {name} {key} {world} {error} {value} ne cut kind actor (ORemove other) exact =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORemove other))) Refl exact kind Refl
  where
    0 inspect : (root : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORemove other)) = root ->
      classifyNative ne cut (the (Action name key value world error) (ORemove other)) = controlClass kind actor ->
      (wanted : Bool) -> kind = wanted -> ORemove other = generatedOrchestrationAction name key world error value wanted actor
    inspect True root same wanted _ = void (rootNotControl kind actor (trans (sym (rewrite root in Refl)) same))
    inspect False root same True wanted = cong ORemove (justInjective (cong snd
      (trans (sym (rewrite root in Refl)) (trans same (cong (\k => controlClass k actor) wanted)))))
    inspect False root same False wanted = void (retireNotRemoveClass actor other
      (sym (trans (sym (rewrite root in Refl)) (trans same (cong (\k => controlClass k actor) wanted)))))

private
0 knownControlClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (kind : Bool) -> (actor : name) ->
  rootCommand ne cut (generatedOrchestrationAction name key world error value kind actor) = False ->
  classifyNative ne cut (generatedOrchestrationAction name key world error value kind actor) = controlClass kind actor
knownControlClass ne cut False actor child = rewrite child in Refl
knownControlClass ne cut True actor child = rewrite child in Refl

||| The complete labelled class consists of one literal control label per
||| native position of this kind. Root controls are excluded at their cuts,
||| not by a bare guess about the raw owner.
export
0 nativeChildControlClassWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry first) = [] -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (kind : Bool) -> (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration actor parent component trace ->
  classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne trace) =
  replicate (length (nativeControlPositions ne kind actor trace))
    (controlClass kind actor, generatedOrchestrationAction name key world error value kind actor)
nativeChildControlClassWord {name} {key} {world} {error} {value} ne ke {first} {end} trace aligned empty unique kind actor birth =
  walk NoTransitions trace Refl
  where
    0 walk : {before : SystemState name key value world error} ->
      (prior : Transitions first before) -> (suffix : Transitions before end) -> appendTransitions prior suffix = trace ->
      classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne suffix) =
      replicate (length (nativeControlPositions ne kind actor suffix))
        (controlClass kind actor, generatedOrchestrationAction name key world error value kind actor)
    walk prior NoTransitions exact = Refl
    walk {before} prior (MoreTransitions step rest) exact =
      observe (matchesControl ne kind actor (transitionAction step)) Refl
      where
        0 later : classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne rest) =
          replicate (length (nativeControlPositions ne kind actor rest))
            (controlClass kind actor, generatedOrchestrationAction name key world error value kind actor)
        later = walk (appendTransitions prior (MoreTransitions step NoTransitions)) rest
          (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) exact)

        0 labelClass : matchesControl ne kind actor (transitionAction step) = True ->
          classifyNative ne before (transitionAction step) = controlClass kind actor
        labelClass yes = trans (cong (classifyNative ne before) label) (knownControlClass ne before kind actor child)
          where
            0 label : transitionAction step = generatedOrchestrationAction name key world error value kind actor
            label = reflectsControl ne kind actor (transitionAction step) yes
            0 child : rootCommand ne before (generatedOrchestrationAction name key world error value kind actor) = False
            child = childControlNotRoot ne ke trace aligned empty unique kind actor
              (MkLocatedActionOccurrence before _ prior step rest label exact) birth

        0 omittedClass : matchesControl ne kind actor (transitionAction step) = False ->
          Not (classifyNative ne before (transitionAction step) = controlClass kind actor)
        omittedClass notIt classHit = absurd (trans (sym notIt)
          (trans (cong (matchesControl ne kind actor) (controlLabelFromClass ne before kind actor (transitionAction step) classHit))
            (acceptsControlSelf {name} {key} {world} {error} {value} ne kind actor)))

        0 observe : (kept : Bool) -> matchesControl ne kind actor (transitionAction step) = kept ->
          classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne (MoreTransitions step rest)) =
          replicate (length (nativeControlPositions ne kind actor (MoreTransitions step rest)))
            (controlClass kind actor, generatedOrchestrationAction name key world error value kind actor)
        observe True yes = rewrite classIncluded ne fst (controlClass kind actor)
            (classifyNative ne before (transitionAction step), transitionAction step) (labelClass yes) in
          rewrite yes in rewrite lengthMap {f = S} (nativeControlPositions ne kind actor rest) in
          cong2 (::) (cong2 (,) (labelClass yes) (reflectsControl ne kind actor (transitionAction step) yes)) later
        observe False no = rewrite classExcluded ne fst (controlClass kind actor)
            (classifyNative ne before (transitionAction step), transitionAction step) (omittedClass no) in
          rewrite no in rewrite lengthMap {f = S} (nativeControlPositions ne kind actor rest) in later

private
0 controlRootImpossible : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (kind : Bool) -> (actor : name) ->
  classifyNative ne cut (generatedOrchestrationAction name key world error value kind actor) = controlClass kind actor ->
  rootCommand ne cut (generatedOrchestrationAction name key world error value kind actor) = False
controlRootImpossible {name} {key} {world} {error} {value} ne cut False actor classified =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORetire actor))) Refl
  where
    0 inspect : (root : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORetire actor)) = root ->
      rootCommand ne cut (the (Action name key value world error) (ORetire actor)) = False
    inspect False no = no
    inspect True yes = void (rootNotControl False actor (trans (sym (rewrite yes in Refl)) classified))
controlRootImpossible {name} {key} {world} {error} {value} ne cut True actor classified =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORemove actor))) Refl
  where
    0 inspect : (root : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORemove actor)) = root ->
      rootCommand ne cut (the (Action name key value world error) (ORemove actor)) = False
    inspect False no = no
    inspect True yes = void (rootNotControl True actor (trans (sym (rewrite yes in Refl)) classified))

||| A class with no possible typed child birth has no possible generated
||| control. This direction covers controls even if the owner was removed.
export
0 noBirthEmptyControlClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry first) = [] -> (kind : Bool) -> (actor : name) ->
  ((parent : name) -> (component : Component key value world error) -> Not (LocatedGeneratedRegistration actor parent component trace)) ->
  classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne trace) = []
noBirthEmptyControlClass {name} {key} {world} {error} {value} ne ke {first} {end} trace aligned empty kind actor noBirth = walk NoTransitions trace Refl
  where
    0 walk : {before : SystemState name key value world error} -> (prior : Transitions first before) ->
      (suffix : Transitions before end) -> appendTransitions prior suffix = trace ->
      classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne suffix) = []
    walk prior NoTransitions exact = Refl
    walk {before} prior (MoreTransitions step rest) exact =
      rewrite classExcluded ne fst (controlClass kind actor) (classifyNative ne before (transitionAction step), transitionAction step) impossibleHead in
      walk (appendTransitions prior (MoreTransitions step NoTransitions)) rest
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) exact)
      where
        0 impossibleHead : Not (classifyNative ne before (transitionAction step) = controlClass kind actor)
        impossibleHead included = contradict included (controlLabelFromClass ne before kind actor (transitionAction step) included)
          where
            0 contradict : classifyNative ne before (transitionAction step) = controlClass kind actor ->
              (label : transitionAction step = generatedOrchestrationAction name key world error value kind actor) -> Void
            contradict classified label = case childBirthFromNonRootControl ne ke trace aligned empty kind actor
              (MkLocatedActionOccurrence before _ prior step rest label exact)
              (controlRootImpossible ne before kind actor (trans (sym (cong (classifyNative ne before) label)) classified)) of
                (p ** c ** birth) => noBirth p c birth
