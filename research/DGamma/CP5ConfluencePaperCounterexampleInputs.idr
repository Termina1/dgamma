module DGamma.CP5ConfluencePaperCounterexampleInputs

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluencePaperCounterexample
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

data LifecycleTail : {initial, end : CounterState} -> Transitions initial end -> Type where
  EndTail : {state : CounterState} -> LifecycleTail (NoTransitions {state})
  MoreTail : {first, mid, end : CounterState} ->
    (step : Transition first mid) -> (rest : Transitions mid end) ->
    (0 lifecycle : isLifecycleAction (transitionAction step) = True) ->
    LifecycleTail rest -> LifecycleTail (MoreTransitions step rest)

0 consHead : {a : Type} -> {x, y : a} -> {xs, ys : List a} ->
  x :: xs = y :: ys -> x = y
consHead Refl = Refl

0 consTail : {a : Type} -> {x, y : a} -> {xs, ys : List a} ->
  x :: xs = y :: ys -> xs = ys
consTail Refl = Refl

onlyLifecycle : List CounterAction -> Bool
onlyLifecycle [] = True
onlyLifecycle (action :: rest) = isLifecycleAction action && onlyLifecycle rest

0 linearTail : {initial, end : CounterState} ->
  (trace : Transitions initial end) -> (word : List CounterAction) ->
  counterActions trace = word ->
  onlyLifecycle word = True -> LifecycleTail trace
linearTail NoTransitions [] exact lives = EndTail
linearTail NoTransitions (_ :: _) Refl lives impossible
linearTail (MoreTransitions step rest) [] Refl lives impossible
linearTail (MoreTransitions step rest) (action :: actions) exact lives =
  case consHead exact of
    Refl => extend (isLifecycleAction (transitionAction step)) Refl lives
  where
    0 extend : (life : Bool) -> isLifecycleAction (transitionAction step) = life ->
      (life && onlyLifecycle actions) = True -> LifecycleTail (MoreTransitions step rest)
    extend False known Refl impossible
    extend True known remaining =
      MoreTail step rest known (linearTail rest actions (consTail exact) remaining)

data TwoRootFront : {initial, end : CounterState} -> Transitions initial end -> Type where
  PlainRootFront : {initial, afterA, afterB, end : CounterState} ->
    (insertA : Transition initial afterA) -> (insertB : Transition afterA afterB) ->
    (rest : Transitions afterB end) ->
    (0 observedA : transitionAction insertA = OInsert 0 Root (swapComponent A)) ->
    (0 observedB : transitionAction insertB = OInsert 1 Root (swapComponent B)) ->
    LifecycleTail rest ->
    TwoRootFront (MoreTransitions insertA (MoreTransitions insertB rest))

0 observedFront : {initial, end : CounterState} ->
  (trace : Transitions initial end) -> (first, next : RootActor) ->
  counterActions trace = canonicalWord first next -> TwoRootFront trace
observedFront NoTransitions first next Refl impossible
observedFront (MoreTransitions a NoTransitions) first next prf = case consTail prf of Refl impossible
observedFront (MoreTransitions a (MoreTransitions b rest)) first next prf =
  PlainRootFront a b rest (consHead prf) (consHead (consTail prf))
    (linearTail rest [LBegin (rawActor first), LAdvance (rawActor first),
      LBegin (rawActor next), LAdvance (rawActor next)] (consTail (consTail prf)) Refl)

0 caseNotRoot : {before, after : CounterState} ->
  {step : Transition before after} -> isLifecycleAction (transitionAction step) = True ->
  RootOrchestrationStep counterNameEq step -> Void
caseNotRoot life (RootInsertStep action) = case trans (sym (cong isLifecycleAction action)) life of Refl impossible
caseNotRoot life (RootRetireStep _ _ _ action) = case trans (sym (cong isLifecycleAction action)) life of Refl impossible
caseNotRoot life (RootRemoveStep _ _ _ action) = case trans (sym (cong isLifecycleAction action)) life of Refl impossible

0 externalTails : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  LifecycleTail left -> LifecycleTail right ->
  SameExternalOrchestration counterNameEq left right
externalTails (MoreTail step rest life tail) right =
  SkipLeftInternal step rest (caseNotRoot life) (externalTails tail right)
externalTails EndTail (MoreTail step rest life tail) =
  SkipRightInternal step rest (caseNotRoot life) (externalTails EndTail tail)
externalTails EndTail EndTail = SameExternalOrchestrationEnd

0 externalFronts : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  TwoRootFront left -> TwoRootFront right ->
  SameExternalOrchestration counterNameEq left right
externalFronts (PlainRootFront a b rest aEq bEq tails) (PlainRootFront x y more xEq yEq later) =
  MatchExternalInput (OInsert 0 Root (swapComponent A)) a (MoreTransitions b rest)
    (RootInsertStep aEq) x (MoreTransitions y more) (RootInsertStep xEq) aEq xEq
    (MatchExternalInput (OInsert 1 Root (swapComponent B)) b rest (RootInsertStep bEq)
      y more (RootInsertStep yEq) bEq yEq (externalTails tails later))

0 lifecycleNotBirth : (action : CounterAction) -> isLifecycleAction action = True ->
  (isExternalRootBirthAction action = False, isGeneratedRegistrationAction action = False)
lifecycleNotBirth (OInsert _ _ _) Refl impossible
lifecycleNotBirth (ORetire _) Refl impossible
lifecycleNotBirth (ORemove _) Refl impossible
lifecycleNotBirth (LBegin _) _ = (Refl, Refl)
lifecycleNotBirth (LAdvance _) _ = (Refl, Refl)
lifecycleNotBirth (LDivert _) _ = (Refl, Refl)
lifecycleNotBirth (LLeave _) _ = (Refl, Refl)
lifecycleNotBirth (LUnload _) _ = (Refl, Refl)

0 rootBirthTails : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  (lo, ro : Nat) -> LifecycleTail left -> LifecycleTail right ->
  ExternalRootBirthCorrespondence identityRegistrationGenerationBijection lo left ro right
rootBirthTails lo ro (MoreTail step rest life tail) right =
  SkipLeftNonExternalRootBirth (transitionAction step) step rest Refl
    (fst (lifecycleNotBirth (transitionAction step) life)) (rootBirthTails (S lo) ro tail right)
rootBirthTails lo ro EndTail (MoreTail step rest life tail) =
  SkipRightNonExternalRootBirth (transitionAction step) step rest Refl
    (fst (lifecycleNotBirth (transitionAction step) life)) (rootBirthTails lo (S ro) EndTail tail)
rootBirthTails lo ro EndTail EndTail = ExternalRootBirthCorrespondenceEnd

0 rootBirthFronts : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  TwoRootFront left -> TwoRootFront right ->
  ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 left 0 right
rootBirthFronts (PlainRootFront a b rest aEq bEq tails) (PlainRootFront x y more xEq yEq later) =
  MatchExternalRootBirth a (MoreTransitions b rest) x (MoreTransitions y more) aEq xEq Refl
    (MatchExternalRootBirth b rest y more bEq yEq Refl (rootBirthTails 2 2 tails later))

0 treeFromTails : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  (lo, ro : Nat) -> (ls, rs : RegistrationIndexState Nat) ->
  LifecycleTail left -> LifecycleTail right ->
  RegistrationTraceCorrespondence counterNameEq identityRegistrationGenerationBijection
    lo ls left (scanInput lo ls left) ro rs right (scanInput ro rs right) [] []
treeFromTails lo ro ls rs (MoreTail step rest life tail) right =
  SkipLeftNonRegistration (transitionAction step) step rest Refl
    (snd (lifecycleNotBirth (transitionAction step) life))
    (treeFromTails (S lo) ro (advanceRegistrationIndex @{counterNameEq} lo (transitionAction step) ls) rs tail right)
treeFromTails lo ro ls rs EndTail (MoreTail step rest life tail) =
  SkipRightNonRegistration (transitionAction step) step rest Refl
    (snd (lifecycleNotBirth (transitionAction step) life))
    (treeFromTails lo (S ro) ls (advanceRegistrationIndex @{counterNameEq} ro (transitionAction step) rs) EndTail tail)
treeFromTails lo ro ls rs EndTail EndTail = RegistrationCorrespondenceEnd

0 treeFromFronts : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  TwoRootFront left -> TwoRootFront right ->
  RegistrationTraceCorrespondence counterNameEq identityRegistrationGenerationBijection
    0 DGamma.CP3.emptyRegistrationIndex left (scanInput 0 DGamma.CP3.emptyRegistrationIndex left)
    0 DGamma.CP3.emptyRegistrationIndex right (scanInput 0 DGamma.CP3.emptyRegistrationIndex right) [] []
treeFromFronts (PlainRootFront a b rest aEq bEq tails) (PlainRootFront x y more xEq yEq later) =
  SkipLeftNonRegistration (transitionAction a) a (MoreTransitions b rest) Refl
    (cong isGeneratedRegistrationAction aEq)
    (SkipLeftNonRegistration (transitionAction b) b rest Refl
      (cong isGeneratedRegistrationAction bEq)
      (SkipRightNonRegistration (transitionAction x) x (MoreTransitions y more) Refl
        (cong isGeneratedRegistrationAction xEq)
        (SkipRightNonRegistration (transitionAction y) y more Refl
          (cong isGeneratedRegistrationAction yEq) (treeFromTails 2 2 _ _ tails later))))

0 makeInputs : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  (frontL : TwoRootFront left) -> (frontR : TwoRootFront right) ->
  (tree : RegistrationCorrespondenceByGeneration counterNameEq
    identityRegistrationGenerationBijection left right) ->
  leftFinalGenerations tree = rightFinalGenerations tree ->
  SameOrchestrationModuloGenerated counterNameEq counterKeyEq left right
makeInputs frontL frontR tree live = MkSameOrchestrationModuloGenerated
  identityRegistrationGenerationBijection (externalFronts frontL frontR)
  (rootBirthFronts frontL frontR) tree
  (MkCurrentEndpointRenaming identityNameBijection (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
    (\actor, generation, found => Right (generation ** (Refl,
      trans (cong (lookupCurrentGeneration @{counterNameEq} actor) (sym live)) found)))
    (\actor, generation, found => Right (generation ** (Refl,
      trans (cong (lookupCurrentGeneration @{counterNameEq} actor) live) found))))

0 scannedInputs : {li, lf, ri, rf : CounterState} ->
  {left : Transitions li lf} -> {right : Transitions ri rf} ->
  (frontL : TwoRootFront left) -> (frontR : TwoRootFront right) ->
  indexedLiveGenerations (scanInput 0 DGamma.CP3.emptyRegistrationIndex left) =
  indexedLiveGenerations (scanInput 0 DGamma.CP3.emptyRegistrationIndex right) ->
  SameOrchestrationModuloGenerated counterNameEq counterKeyEq left right
scannedInputs {left} {right} frontL frontR live = makeInputs frontL frontR
  (MkRegistrationCorrespondenceByGeneration
    (scanInput 0 DGamma.CP3.emptyRegistrationIndex left)
    (scanInput 0 DGamma.CP3.emptyRegistrationIndex right) (treeFromFronts frontL frontR)) live

||| Satisfies the host witness for the paper's same orchestration hypothesis,
||| including both historical root births and the identity endpoint bijection.
export
0 counterSameInputs : SameOrchestrationModuloGenerated
  counterNameEq counterKeyEq (fst (DPair.snd runAB)) (fst (DPair.snd runBA))
counterSameInputs = scannedInputs
  (observedFront (fst (DPair.snd runAB)) A B wordAB)
  (observedFront (fst (DPair.snd runBA)) B A wordBA) sameCurrentNames

0 noTailBirth : {initial, end : CounterState} -> {trace : Transitions initial end} ->
  LifecycleTail trace -> (i : Nat) -> rawInsertionNameAt Nat Void Ambient Void NoValues i trace = Nothing
noTailBirth EndTail i = Refl
noTailBirth (MoreTail (Fired _ _ (OInsert _ _ _) _ _) rest Refl tail) Z impossible
noTailBirth (MoreTail (Fired _ _ (ORetire _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail (Fired _ _ (ORemove _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail (Fired _ _ (LBegin _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail (Fired _ _ (LAdvance _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail (Fired _ _ (LDivert _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail (Fired _ _ (LLeave _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail (Fired _ _ (LUnload _) _ _) rest life tail) Z = Refl
noTailBirth (MoreTail step rest life tail) (S i) = noTailBirth tail i

birthAtFront : Nat -> Maybe Nat
birthAtFront Z = Just 0
birthAtFront (S Z) = Just 1
birthAtFront (S (S i)) = Nothing

0 frontBirths : {initial, end : CounterState} -> {trace : Transitions initial end} ->
  TwoRootFront trace -> (i : Nat) -> rawInsertionNameAt Nat Void Ambient Void NoValues i trace = birthAtFront i
frontBirths (PlainRootFront a b rest aEq bEq tail) Z =
  rawInsertionNameAtHead Nat Void Ambient Void NoValues 0 Root (swapComponent A) a (MoreTransitions b rest) aEq
frontBirths (PlainRootFront a b rest aEq bEq tail) (S Z) =
  rawInsertionNameAtHead Nat Void Ambient Void NoValues 1 Root (swapComponent B) b rest bEq
frontBirths (PlainRootFront a b rest aEq bEq tail) (S (S i)) = noTailBirth tail i

0 sameBirthPosition : (i, j, name : Nat) ->
  birthAtFront i = Just name -> birthAtFront j = Just name -> i = j
sameBirthPosition Z Z name l r = Refl
sameBirthPosition Z (S Z) Z Refl Refl impossible
sameBirthPosition (S Z) Z (S Z) Refl Refl impossible
sameBirthPosition (S Z) (S Z) name l r = Refl
sameBirthPosition (S (S i)) j name Refl r impossible
sameBirthPosition i (S (S j)) name l Refl impossible

0 frontUnique : {initial, end : CounterState} -> {trace : Transitions initial end} ->
  TwoRootFront trace -> UniqueRawNameInsertions Nat Void Ambient Void NoValues counterNameEq counterKeyEq trace
frontUnique {trace} front = MkUniqueRawNameInsertions $ \name, lp, rp, lc, rc, left, right =>
  sameBirthPosition (locatedActionOrdinal left) (locatedActionOrdinal right) name
    (trans (sym (frontBirths front (locatedActionOrdinal left)))
      (rawInsertionNameAtLocated Nat Void Ambient Void NoValues trace name lp lc left))
    (trans (sym (frontBirths front (locatedActionOrdinal right)))
      (rawInsertionNameAtLocated Nat Void Ambient Void NoValues trace name rp rc right))

export
0 counterUniqueAB : UniqueRawNameInsertions Nat Void Ambient Void NoValues
  counterNameEq counterKeyEq (fst (DPair.snd runAB))
counterUniqueAB = frontUnique (observedFront (fst (DPair.snd runAB)) A B wordAB)

export
0 counterUniqueBA : UniqueRawNameInsertions Nat Void Ambient Void NoValues
  counterNameEq counterKeyEq (fst (DPair.snd runBA))
counterUniqueBA = frontUnique (observedFront (fst (DPair.snd runBA)) B A wordBA)

||| Definition 69 holds on both native traces; the key type is empty.
export
0 counterProvisionsTotal : {initial, end : CounterState} ->
  (trace : Transitions initial end) -> TraceComponentsTotal counterNameEq counterKeyEq trace
counterProvisionsTotal NoTransitions = TraceComponentsTotalEnd
counterProvisionsTotal (MoreTransitions step rest) =
  TraceComponentsTotalStep step rest (\_, _, _, k, _ => void k) (counterProvisionsTotal rest)

||| The contradiction also holds at the exact CP3 endpoint relation, even
||| allowing deletion of arbitrary certified vestigial generations.
export
0 counterInputsCannotConverge : (renaming : NameBijection Nat) ->
  Not (SystemEquivalentByRenamingModuloVestigial Nat Void Ambient Void NoValues
    counterNameEq counterKeyEq (generatedRegistrationTree counterSameInputs) renaming)
counterInputsCannotConverge renaming related =
  exactAmbientImpossible {left = DPair.fst runAB} {right = DPair.fst runBA}
    (snd (DPair.snd runAB)) (snd (DPair.snd runBA)) (exactRenamedAmbient related)
