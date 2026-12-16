||| Counterexample to Theorem 73(2) with the same literal orchestration inputs
||| as well as `SameOrchestrationModuloGenerated`. Paper lines 2309–2310.
|||
||| Start empty with ambient False. Root 0 always registers the toggle child
||| and then the identity child, at its Iter and Finish respectively (Def. 47,
||| lines 1315–1318). Use names (1,2) on the first run and (2,1) on the second.
||| The common orchestrator retires raw name 1 after the two births. In both
||| runs 0 and 2 have one complete open episode; 1 has none. Root insertion
||| is first, generated retirement follows its birth, and the only support
||| edge orders 0 before 2. Thus both schedules already have the required
||| canonical episode order; no sorting or root-availability issue is used.
|||
||| Definition 60 (lines 1865–1884): the parent's maps and yielded retirements
||| touch only registry controls. The other iterators touch no registry or
||| tables: one toggles the ambient bit, and one is identity. Their inverses
||| are respectively the same fixed toggle and identity. The parent's
||| applicability is independent of the bit, so even its registration guards
||| are unchanged by these maps. Generators of distinct fibers therefore
||| commute, including inverses, and no foreign transformation changes a
||| yielded inverse, continuation, or registration component. All lists of
||| dependencies/provisions are empty and both executions finish successfully.
|||
||| The birth correspondence exchanges 1 and 2, while the literal retirement
||| fixes 1. The proof at lines 2355–2361 assumes these two correspondences
||| agree. They do not: the first endpoint leaves the identity child active,
||| and the second leaves the toggle child active. Lemma 56 cannot rename an
||| ambient bit. If "same orchestration" is instead intended to compare all
||| generated controls under the birth correspondence, that extra agreement
||| excludes the example; matching inputs and births separately is insufficient.
module DGamma.CP5CanonicalPaperCounterexample

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
[ControlVoidEquality] DecEq Void where
  decEq x _ = void x

public export
noKeys : DecEq Void
noKeys = ControlVoidEquality

public export
controlNames : DecEq Nat
controlNames = %search

public export
0 rightResult : {e, a : Type} -> {x, y : a} -> Right {a = e} x = Right y -> x = y
rightResult Refl = Refl

public export
changeWorld : (Bool -> Bool) -> LocalState Void (const Unit) Bool emptySpec ->
  LocalState Void (const Unit) Bool emptySpec
changeWorld change (MkLocalState bit table) = MkLocalState (change bit) table

public export
0 toggleTwice : (s : LocalState Void (const Unit) Bool emptySpec) ->
  changeWorld not (changeWorld not s) = s
toggleTwice (MkLocalState False _) = Refl
toggleTwice (MkLocalState True _) = Refl

public export
worldStep : (tag : Maybe Nat) -> (change : Bool -> Bool) ->
  (0 involution : (s : LocalState Void (const Unit) Bool emptySpec) -> changeWorld change (changeWorld change s) = s) ->
  StepEffect Void (const Unit) Bool Void [] emptySpec
worldStep tag change involution = MkStepEffect tag
  (\NoDepValues, before => Right (changeWorld change before, changeWorld change))
  (\NoDepValues, before, after, inverse, outcome, canonical =>
    case rightResult outcome of
      Refl => case before of
        MkLocalState bit table =>
          trans (cong (changeWorld change)
            (cong (\s => MkLocalState (change bit) (localTable s)) canonical))
            (involution (MkLocalState bit table)))

public export
0 idTwice : (s : LocalState Void (const Unit) Bool emptySpec) ->
  changeWorld id (changeWorld id s) = s
idTwice (MkLocalState _ _) = Refl

public export
rootControl : Component Void (const Unit) Bool Void
rootControl = MkComponent emptySpec emptySpec
  [worldStep (Just 0) id idTwice, worldStep (Just 1) id idTwice]

public export
childToggle : Component Void (const Unit) Bool Void
childToggle = MkComponent emptySpec emptySpec [worldStep Nothing not toggleTwice]

public export
childIdentity : Component Void (const Unit) Bool Void
childIdentity = MkComponent emptySpec emptySpec [worldStep Nothing id idTwice]

public export
ControlState : Type
ControlState = SystemState Nat Void (const Unit) Bool Void

public export
ControlAction : Type
ControlAction = Action Nat Void (const Unit) Bool Void

public export
controlStart : ControlState
controlStart = MkSystemState False emptyContext

||| False draws 1 for the toggler and 2 for the identity, True draws the reverse.
||| The paper's combined Register/L-Iter and Register/L-Finish are represented
||| by consecutive generated O-Insert and L-Advance in the native calculus.
public export
controlTail : Bool -> List ControlAction
controlTail crossed =
  [LBegin 0, OInsert (if crossed then 2 else 1) (ChildOf 0) childToggle, LAdvance 0,
   OInsert (if crossed then 1 else 2) (ChildOf 0) childIdentity, LAdvance 0,
   ORetire 1, LBegin 2, LAdvance 2]

public export
controlWord : Bool -> List ControlAction
controlWord crossed = OInsert Z Root rootControl :: controlTail crossed

public export
0 obtain : {a : Type} -> (result : Maybe a) -> isJust result = True -> a
obtain (Just value) _ = value
obtain Nothing Refl impossible

||| Keep action labels correlated with the actual dependent trace so that the
||| input witness can be proved by structural recursion, not tape normalization.
public export
data RunsControlWord : {first, last : ControlState} ->
  List ControlAction -> Transitions first last -> Type where
  ControlEnd : {state : ControlState} -> RunsControlWord [] (NoTransitions {state})
  ControlNext : {first, middle, last : ControlState} ->
    {action : ControlAction} -> {word : List ControlAction} ->
    (step : Transition first middle) -> (rest : Transitions middle last) ->
    (0 label : transitionAction step = action) ->
    RunsControlWord word rest -> RunsControlWord (action :: word) (MoreTransitions step rest)

public export
0 executeControls : (start : ControlState) -> (word : List ControlAction) ->
  Maybe (end : ControlState ** trace : Transitions start end ** RunsControlWord word trace)
executeControls start [] = Just (start ** NoTransitions ** ControlEnd)
executeControls start (action :: rest)
  with (checkedApplyAction @{controlNames} @{noKeys} action start) proof fires
  executeControls start (action :: rest) | Nothing = Nothing
  executeControls start (action :: rest) | Just (tag, middle) =
    case executeControls middle rest of
      Nothing => Nothing
      Just (end ** trace ** labels) =>
        Just (end ** MoreTransitions (Fired controlNames noKeys action tag fires) trace **
          ControlNext (Fired controlNames noKeys action tag fires) trace Refl labels)

public export
0 controlTape : (crossed : Bool) ->
  (end : ControlState ** trace : Transitions controlStart end ** RunsControlWord (controlWord crossed) trace)
controlTape False = obtain (executeControls controlStart (controlWord False)) Refl
controlTape True = obtain (executeControls controlStart (controlWord True)) Refl

public export
0 allControlComponentsTotal : {start, end : ControlState} ->
  (trace : Transitions start end) -> TraceComponentsTotal controlNames noKeys trace
allControlComponentsTotal NoTransitions = TraceComponentsTotalEnd
allControlComponentsTotal (MoreTransitions step rest) =
  TraceComponentsTotalStep step rest (\_, _, _, k, _ => void k) (allControlComponentsTotal rest)

public export
0 controlExecution : (crossed : Bool) ->
  CertifiedActionTrace Nat Void Bool Void (const Unit) controlNames noKeys controlStart
controlExecution crossed = MkCertifiedActionTrace
  (DPair.fst (controlTape crossed)) (DPair.fst (DPair.snd (controlTape crossed)))
  (allControlComponentsTotal (DPair.fst (DPair.snd (controlTape crossed))))

||| Definition 53 counts generated O-Insert inside a lifecycle iteration, not
||| as an input. An explicit retire/remove is still an input even when its
||| target was generated. This projection keeps more than CP3's root-only one.
public export
0 orchestrationInputs : {first, last : ControlState} ->
  Transitions first last -> List ControlAction
orchestrationInputs NoTransitions = []
orchestrationInputs (MoreTransitions step rest) =
  case transitionAction step of
    insert@(OInsert _ Root _) => insert :: orchestrationInputs rest
    retire@(ORetire _) => retire :: orchestrationInputs rest
    remove@(ORemove _) => remove :: orchestrationInputs rest
    _ => orchestrationInputs rest

public export
0 sameLiteralOrchestration :
  ( orchestrationInputs (certifiedTrace (controlExecution False))
  , orchestrationInputs (certifiedTrace (controlExecution True)) ) =
  ([OInsert 0 Root rootControl, ORetire 1], [OInsert 0 Root rootControl, ORetire 1])
sameLiteralOrchestration = Refl

public export
0 controlEndpointFacts : (crossed : Bool) ->
  ( quiet @{controlNames} @{noKeys} (certifiedFinal (controlExecution crossed))
  , noFailedFibers (certifiedFinal (controlExecution crossed))
  , supportSet @{controlNames} @{noKeys} (certifiedFinal (controlExecution crossed))
  , worldState (certifiedFinal (controlExecution crossed)) ) = (True, True, [2, 0], crossed)
controlEndpointFacts False = Refl
controlEndpointFacts True = Refl

||| Lemma 56 changes registry names, not the ambient bit. This refutes the
||| endpoint conclusion even with arbitrary (not just birth-compatible) maps
||| and even if all vestigial control entries can be ignored.
public export
0 noRenamingRepairsControlEndpoints :
  {generationMap : RegistrationGenerationBijection Nat} ->
  (registrations : RegistrationCorrespondenceByGeneration controlNames generationMap
    (certifiedTrace (controlExecution False)) (certifiedTrace (controlExecution True))) ->
  (names : NameBijection Nat) ->
  Not (SystemEquivalentByRenamingModuloVestigial Nat Void Bool Void (const Unit)
    controlNames noKeys registrations names)
noRenamingRepairsControlEndpoints registrations names related =
  case exactRenamedAmbient related of Refl impossible

public export
swapChildren : Nat -> Nat
swapChildren 1 = 2
swapChildren 2 = 1
swapChildren n = n

public export
0 swapChildrenInvolution : (n : Nat) -> swapChildren (swapChildren n) = n
swapChildrenInvolution 0 = Refl
swapChildrenInvolution 1 = Refl
swapChildrenInvolution 2 = Refl
swapChildrenInvolution (S (S (S more))) = Refl

public export
controlNameBijection : NameBijection Nat
controlNameBijection = MkNameBijection swapChildren swapChildren swapChildrenInvolution swapChildrenInvolution

public export
swapBirthName : RegistrationGeneration Nat -> RegistrationGeneration Nat
swapBirthName (MkRegistrationGeneration actor ordinal) = MkRegistrationGeneration (swapChildren actor) ordinal

public export
0 swapBirthNameInvolution : (stamp : RegistrationGeneration Nat) -> swapBirthName (swapBirthName stamp) = stamp
swapBirthNameInvolution (MkRegistrationGeneration actor ordinal) =
  cong (\n => MkRegistrationGeneration n ordinal) (swapChildrenInvolution actor)

public export
controlBirthBijection : RegistrationGenerationBijection Nat
controlBirthBijection = MkRegistrationGenerationBijection swapBirthName swapBirthName
  swapBirthNameInvolution swapBirthNameInvolution

private
isNotUnload : ControlAction -> Bool
isNotUnload (LUnload _) = False
isNotUnload _ = True

private
0 neverUnload : {first, last : ControlState} ->
  {trace : Transitions first last} -> {word : List ControlAction} ->
  RunsControlWord word trace -> allRecursive isNotUnload word = True -> NoParentUnload 0 trace
neverUnload ControlEnd _ = NoParentUnloadEnd
neverUnload (ControlNext {action} {word} step rest label labels) allSafe =
  NoParentUnloadStep step rest (\same =>
    absurd (trans (sym (cong isNotUnload (trans (sym label) same)))
      (boolAndLeft (isNotUnload action) (allRecursive isNotUnload word) allSafe)))
    (neverUnload labels (boolAndRight (isNotUnload action) (allRecursive isNotUnload word) allSafe))

||| The word proof pairs births by iteration position and component, even
||| though it deliberately does not identify the generations hit by ORetire.
private
data ControlTreePlan : Nat -> RegistrationIndexState Nat -> RegistrationIndexState Nat ->
  List ControlAction -> List ControlAction -> Type where
  PlanEnd : {at : Nat} -> {idxL, idxR : RegistrationIndexState Nat} ->
    ControlTreePlan at idxL idxR [] []
  PlanOther : {at : Nat} -> {idxL, idxR : RegistrationIndexState Nat} ->
    {actL, actR : ControlAction} -> {wordL, wordR : List ControlAction} ->
    (0 otherL : isGeneratedRegistrationAction actL = False) ->
    (0 otherR : isGeneratedRegistrationAction actR = False) ->
    ControlTreePlan (S at)
      (advanceRegistrationIndex @{controlNames} at actL idxL)
      (advanceRegistrationIndex @{controlNames} at actR idxR) wordL wordR ->
    ControlTreePlan at idxL idxR (actL :: wordL) (actR :: wordR)
  PlanBirth : {at, childL, childR : Nat} -> {idxL, idxR : RegistrationIndexState Nat} ->
    {componentL, componentR : Component Void (const Unit) Bool Void} -> {wordL, wordR : List ControlAction} ->
    (0 openL : allRecursive isNotUnload wordL = True) ->
    (0 openR : allRecursive isNotUnload wordR = True) ->
    RegistrationEventMatch controlBirthBijection
      (registrationEventAt @{controlNames} at idxL childL 0 componentL)
      (registrationEventAt @{controlNames} at idxR childR 0 componentR) ->
    ControlTreePlan (S at)
      (advanceSurvivingRegistrationIndex @{controlNames} at childL 0 componentL idxL)
      (advanceSurvivingRegistrationIndex @{controlNames} at childR 0 componentR idxR) wordL wordR ->
    ControlTreePlan at idxL idxR (OInsert childL (ChildOf Z) componentL :: wordL)
      (OInsert childR (ChildOf Z) componentR :: wordR)

private
0 noEventUnload : {first, last : ControlState} ->
  {trace : Transitions first last} -> {word : List ControlAction} ->
  (at : Nat) -> (index : RegistrationIndexState Nat) -> (child : Nat) ->
  (component : Component Void (const Unit) Bool Void) ->
  RunsControlWord word trace -> allRecursive isNotUnload word = True ->
  NoParentUnload (eventParent (registrationEventAt @{controlNames} at index child 0 component)) trace
noEventUnload at (MkRegistrationIndexState live parents counts deleted) child component labels yes =
  neverUnload labels yes

private
0 plannedIndex : {at : Nat} -> {idxL, idxR : RegistrationIndexState Nat} ->
  {wordL, wordR : List ControlAction} ->
  (right : Bool) -> ControlTreePlan at idxL idxR wordL wordR -> RegistrationIndexState Nat
plannedIndex {idxL} False PlanEnd = idxL
plannedIndex {idxR} True PlanEnd = idxR
plannedIndex right (PlanOther _ _ tail) = plannedIndex right tail
plannedIndex right (PlanBirth _ _ _ tail) = plannedIndex right tail

private
0 runTreePlan : {at : Nat} -> {idxL, idxR : RegistrationIndexState Nat} ->
  {firstL, endL, firstR, endR : ControlState} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  {wordL, wordR : List ControlAction} ->
  (plan : ControlTreePlan at idxL idxR wordL wordR) ->
  RunsControlWord wordL left -> RunsControlWord wordR right ->
  RegistrationTraceCorrespondence controlNames controlBirthBijection at idxL left
    (plannedIndex False plan) at idxR right (plannedIndex True plan) [] []
runTreePlan PlanEnd left right = case left of
  ControlEnd => case right of
    ControlEnd => RegistrationCorrespondenceEnd
runTreePlan (PlanOther {actL} {actR} otherL otherR plan) left right = case left of
  ControlNext headL tailL labelL nextL => case right of
    ControlNext headR tailR labelR nextR =>
      SkipLeftNonRegistration actL headL tailL labelL otherL
        (SkipRightNonRegistration actR headR tailR labelR otherR (runTreePlan plan nextL nextR))
runTreePlan {at} {idxL} {idxR} (PlanBirth {childL} {childR} {componentL} {componentR} openL openR matched plan) left right =
  case left of
    ControlNext headL tailL labelL nextL => case right of
      ControlNext headR tailR labelR nextR =>
        QueueLeftGeneratedRegistration headL tailL labelL
          (MkSurvivingRegistration (leftMatchedActivation matched) (leftActivationPresent matched)
            (noEventUnload at idxL childL componentL nextL openL))
          (MatchRightWithPendingLeft headR tailR labelR
            (MkSurvivingRegistration (rightMatchedActivation matched) (rightActivationPresent matched)
              (noEventUnload at idxR childR componentR nextR openR))
            [] (registrationEventAt @{controlNames} at idxL childL 0 componentL) [] matched (runTreePlan plan nextL nextR))

private
0 controlTreePlan : ControlTreePlan 0 emptyRegistrationIndex emptyRegistrationIndex
  (controlWord False) (controlWord True)
controlTreePlan =
  PlanOther Refl Refl (PlanOther Refl Refl
  (PlanBirth Refl Refl event (PlanOther Refl Refl
  (PlanBirth Refl Refl event (PlanOther Refl Refl
  (PlanOther Refl Refl (PlanOther Refl Refl
  (PlanOther Refl Refl PlanEnd))))))))
  where
    rootEpisode : RegistrationActivation Nat
    rootEpisode = MkRegistrationActivation (MkRegistrationGeneration 0 0) 1
    0 event : {l, r : RegistrationEvent Nat Void Bool Void (const Unit)} ->
      eventComponent l = eventComponent r =>
      eventParentActivation l = Just rootEpisode =>
      eventParentActivation r = Just rootEpisode =>
      generationForward controlBirthBijection (eventChildGeneration l) = eventChildGeneration r =>
      eventChildPosition l = eventChildPosition r =>
      RegistrationEventMatch controlBirthBijection l r
    event @{comps} @{left} @{right} @{births} @{pos} =
      MkRegistrationEventMatch comps rootEpisode rootEpisode left right births Refl pos

public export
0 controlLabels : (crossed : Bool) ->
  RunsControlWord (controlWord crossed) (certifiedTrace (controlExecution crossed))
controlLabels crossed = DPair.snd (DPair.snd (controlTape crossed))

private
0 treeFromWords : {firstL, endL, firstR, endR : ControlState} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  RunsControlWord (controlWord False) left -> RunsControlWord (controlWord True) right ->
  RegistrationCorrespondenceByGeneration controlNames controlBirthBijection left right
treeFromWords left right = MkRegistrationCorrespondenceByGeneration
  (plannedIndex False controlTreePlan) (plannedIndex True controlTreePlan)
  (runTreePlan controlTreePlan left right)

export
0 controlMatchedTree : RegistrationCorrespondenceByGeneration controlNames controlBirthBijection
  (certifiedTrace (controlExecution False)) (certifiedTrace (controlExecution True))
controlMatchedTree = treeFromWords
  {firstL = controlStart} {endL = certifiedFinal (controlExecution False)}
  {firstR = controlStart} {endR = certifiedFinal (controlExecution True)}
  {left = certifiedTrace (controlExecution False)} {right = certifiedTrace (controlExecution True)}
  (controlLabels False) (controlLabels True)

private
isRootAt : ControlState -> Nat -> Bool
isRootAt state n = case lookupFiber @{controlNames} n (registry state) of
  Just fiber => case fiberParent fiber of Root => True; ChildOf _ => False
  Nothing => False

private
rootInput : ControlState -> ControlAction -> Bool
rootInput _ (OInsert _ Root _) = True
rootInput state (ORetire n) = isRootAt state n
rootInput state (ORemove n) = isRootAt state n
rootInput _ _ = False

private
0 rootInputSound : {first, next : ControlState} ->
  (step : Transition first next) -> RootOrchestrationStep controlNames step ->
  rootInput first (transitionAction step) = True
rootInputSound step (RootInsertStep label) = rewrite label in Refl
rootInputSound step (RootRetireStep fiber found parent label) =
  rewrite label in rewrite found in rewrite parent in Refl
rootInputSound step (RootRemoveStep fiber found parent label) =
  rewrite label in rewrite found in rewrite parent in Refl

private
0 rootless : {first, last : ControlState} -> Transitions first last -> Bool
rootless NoTransitions = True
rootless (MoreTransitions {first} step rest) = not (rootInput first (transitionAction step)) && rootless rest

private
0 rootlessTrace : {first, last : ControlState} ->
  (trace : Transitions first last) -> rootless trace = True -> NoRootOrchestration controlNames trace
rootlessTrace NoTransitions _ = NoRootOrchestrationEnd
rootlessTrace (MoreTransitions {first} step rest) checked =
  NoRootOrchestrationStep step rest
    (\root => absurd (trans (sym (cong not (rootInputSound step root)))
      (boolAndLeft (not (rootInput first (transitionAction step))) (rootless rest) checked)))
    (rootlessTrace rest (boolAndRight (not (rootInput first (transitionAction step))) (rootless rest) checked))

private
0 afterHeadRootless : {first, last : ControlState} -> Transitions first last -> Bool
afterHeadRootless NoTransitions = True
afterHeadRootless (MoreTransitions _ rest) = rootless rest

private
0 noRootBirth : {first, next : ControlState} ->
  (step : Transition first next) -> Not (RootOrchestrationStep controlNames step) ->
  isExternalRootBirthAction (transitionAction step) = False
noRootBirth step@(Fired _ _ (OInsert _ Root _) _ _) reject = void (reject (RootInsertStep Refl))
noRootBirth (Fired _ _ (OInsert _ (ChildOf _) _) _ _) _ = Refl
noRootBirth (Fired _ _ (ORetire _) _ _) _ = Refl
noRootBirth (Fired _ _ (ORemove _) _ _) _ = Refl
noRootBirth (Fired _ _ (LBegin _) _ _) _ = Refl
noRootBirth (Fired _ _ (LAdvance _) _ _) _ = Refl
noRootBirth (Fired _ _ (LDivert _) _ _) _ = Refl
noRootBirth (Fired _ _ (LLeave _) _ _) _ = Refl
noRootBirth (Fired _ _ (LUnload _) _ _) _ = Refl

private
0 traceSkipRight : {firstL, firstR, endR : ControlState} ->
  {right : Transitions firstR endR} -> {atL, atR : Nat} ->
  NoRootOrchestration controlNames right ->
  (SameExternalOrchestration controlNames (NoTransitions {state = firstL}) right,
   ExternalRootBirthCorrespondence controlBirthBijection atL (NoTransitions {state = firstL}) atR right)
traceSkipRight NoRootOrchestrationEnd = (SameExternalOrchestrationEnd, ExternalRootBirthCorrespondenceEnd)
traceSkipRight (NoRootOrchestrationStep step rest reject tail) = case traceSkipRight tail of
  (inputs, births) => (SkipRightInternal step rest reject inputs,
    SkipRightNonExternalRootBirth (transitionAction step) step rest Refl (noRootBirth step reject) births)

private
0 traceSkipLeft : {firstL, endL, firstR, endR : ControlState} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} -> {atL, atR : Nat} ->
  NoRootOrchestration controlNames left -> NoRootOrchestration controlNames right ->
  (SameExternalOrchestration controlNames left right,
   ExternalRootBirthCorrespondence controlBirthBijection atL left atR right)
traceSkipLeft NoRootOrchestrationEnd right = traceSkipRight right
traceSkipLeft (NoRootOrchestrationStep step rest reject tail) right = case traceSkipLeft tail right of
  (inputs, births) => (SkipLeftInternal step rest reject inputs,
    SkipLeftNonExternalRootBirth (transitionAction step) step rest Refl (noRootBirth step reject) births)

private
0 matchSingleRoot : {endL, endR : ControlState} -> {wordL, wordR : List ControlAction} ->
  {left : Transitions controlStart endL} -> {right : Transitions controlStart endR} ->
  RunsControlWord (OInsert Z Root rootControl :: wordL) left ->
  RunsControlWord (OInsert Z Root rootControl :: wordR) right ->
  afterHeadRootless left = True -> afterHeadRootless right = True ->
  (SameExternalOrchestration controlNames left right,
   ExternalRootBirthCorrespondence controlBirthBijection 0 left 0 right)
matchSingleRoot (ControlNext headL tailL labelL _) right checkedL checkedR = case right of
  ControlNext headR tailR labelR _ =>
    case traceSkipLeft (rootlessTrace tailL checkedL) (rootlessTrace tailR checkedR) of
      (inputs, births) => (MatchExternalInput (OInsert 0 Root rootControl)
        headL tailL (RootInsertStep labelL) headR tailR (RootInsertStep labelR) labelL labelR inputs,
        MatchExternalRootBirth headL tailL headR tailR labelL labelR Refl births)

private
0 controlGenerations : Bool -> GenerationEnvironment Nat
controlGenerations crossed = indexedLiveGenerations (plannedIndex crossed controlTreePlan)

private
0 coupleGeneration : (crossed : Bool) -> (n : Nat) -> (stamp : RegistrationGeneration Nat) ->
  lookupCurrentGeneration @{controlNames} n (controlGenerations crossed) = Just stamp ->
  (peer : RegistrationGeneration Nat **
    (swapBirthName stamp = peer,
     lookupCurrentGeneration @{controlNames} (swapChildren n) (controlGenerations (not crossed)) = Just peer))
coupleGeneration False Z _ Refl = (_ ** (Refl, Refl))
coupleGeneration False (S Z) _ Refl = (_ ** (Refl, Refl))
coupleGeneration False (S (S Z)) _ Refl = (_ ** (Refl, Refl))
coupleGeneration False (S (S (S rest))) _ absent = void (nothingIsNotJust absent)
coupleGeneration True Z _ Refl = (_ ** (Refl, Refl))
coupleGeneration True (S Z) _ Refl = (_ ** (Refl, Refl))
coupleGeneration True (S (S Z)) _ Refl = (_ ** (Refl, Refl))
coupleGeneration True (S (S (S rest))) _ absent = void (nothingIsNotJust absent)

private
0 parentAt : ControlState -> Nat -> Maybe (Parent Nat)
parentAt state n = map fiberParent (lookupFiber @{controlNames} n (registry state))

private
0 rootFixed : (state : ControlState) ->
  parentAt state 1 = Just (ChildOf Z) -> parentAt state 2 = Just (ChildOf Z) ->
  (n : Nat) -> (fiber : Fiber Nat Void (const Unit) Bool Void) ->
  lookupFiber @{controlNames} n (registry state) = Just fiber -> fiberParent fiber = Root -> swapChildren n = n
rootFixed state _ _ Z fiber found root = Refl
rootFixed state child1 _ (S Z) fiber found root =
  case trans (sym child1) (trans (cong (map fiberParent) found) (cong Just root)) of Refl impossible
rootFixed state _ child2 (S (S Z)) fiber found root =
  case trans (sym child2) (trans (cong (map fiberParent) found) (cong Just root)) of Refl impossible
rootFixed state _ _ (S (S (S more))) fiber found root = Refl

private
0 endpointFromRoster : {endL, endR : ControlState} ->
  {left : Transitions controlStart endL} -> {right : Transitions controlStart endR} ->
  (tree : RegistrationCorrespondenceByGeneration controlNames controlBirthBijection left right) ->
  leftFinalGenerations tree = controlGenerations False ->
  rightFinalGenerations tree = controlGenerations True ->
  parentAt endL 1 = Just (ChildOf Z) -> parentAt endL 2 = Just (ChildOf Z) ->
  parentAt endR 1 = Just (ChildOf Z) -> parentAt endR 2 = Just (ChildOf Z) ->
  CurrentEndpointRenaming controlNames noKeys controlBirthBijection left right tree
endpointFromRoster {endL} {endR} tree censusL censusR left1 left2 right1 right2 =
  MkCurrentEndpointRenaming controlNameBijection
    (rootFixed endL left1 left2) (rootFixed endR right1 right2)
    (\n, stamp, found => Right (rewrite censusR in coupleGeneration False n stamp
      (trans (cong (lookupCurrentGeneration @{controlNames} n) (sym censusL)) found)))
    (\n, stamp, found => Right (rewrite censusL in coupleGeneration True n stamp
      (trans (cong (lookupCurrentGeneration @{controlNames} n) (sym censusR)) found)))

private
0 controlRootlessFacts : (crossed : Bool) -> afterHeadRootless (certifiedTrace (controlExecution crossed)) = True
controlRootlessFacts False = Refl
controlRootlessFacts True = Refl

private
0 controlRootInputs :
  (SameExternalOrchestration controlNames
    (certifiedTrace (controlExecution False)) (certifiedTrace (controlExecution True)),
   ExternalRootBirthCorrespondence controlBirthBijection 0
    (certifiedTrace (controlExecution False)) 0 (certifiedTrace (controlExecution True)))
controlRootInputs = matchSingleRoot
  {endL = certifiedFinal (controlExecution False)} {endR = certifiedFinal (controlExecution True)}
  {wordL = controlTail False} {wordR = controlTail True}
  {left = certifiedTrace (controlExecution False)} {right = certifiedTrace (controlExecution True)}
  (controlLabels False) (controlLabels True) (controlRootlessFacts False) (controlRootlessFacts True)

private
0 admitControlWords : {endL, endR : ControlState} ->
  {left : Transitions controlStart endL} -> {right : Transitions controlStart endR} ->
  RunsControlWord (controlWord False) left -> RunsControlWord (controlWord True) right ->
  SameExternalOrchestration controlNames left right ->
  ExternalRootBirthCorrespondence controlBirthBijection 0 left 0 right ->
  parentAt endL 1 = Just (ChildOf Z) -> parentAt endL 2 = Just (ChildOf Z) ->
  parentAt endR 1 = Just (ChildOf Z) -> parentAt endR 2 = Just (ChildOf Z) ->
  SameOrchestrationModuloGenerated controlNames noKeys left right
admitControlWords {left} {right} labelsL labelsR external roots left1 left2 right1 right2 =
  MkSameOrchestrationModuloGenerated controlBirthBijection external roots tree
    (endpointFromRoster tree Refl Refl left1 left2 right1 right2)
  where
    0 tree : RegistrationCorrespondenceByGeneration controlNames controlBirthBijection left right
    tree = treeFromWords labelsL labelsR

private
0 controlChildFacts : (crossed : Bool) ->
  (parentAt (certifiedFinal (controlExecution crossed)) 1 = Just (ChildOf Z),
   parentAt (certifiedFinal (controlExecution crossed)) 2 = Just (ChildOf Z))
controlChildFacts False = (Refl, Refl)
controlChildFacts True = (Refl, Refl)

||| The existing premise couples both generated births and all current raw
||| names, but still admits the mismatched generated retirement.
export
0 controlSameInputs : SameOrchestrationModuloGenerated controlNames noKeys
  (certifiedTrace (controlExecution False)) (certifiedTrace (controlExecution True))
controlSameInputs = admitControlWords
  {endL = certifiedFinal (controlExecution False)} {endR = certifiedFinal (controlExecution True)}
  {left = certifiedTrace (controlExecution False)} {right = certifiedTrace (controlExecution True)}
  (controlLabels False) (controlLabels True) (fst controlRootInputs) (snd controlRootInputs)
  (fst (controlChildFacts False)) (snd (controlChildFacts False))
  (fst (controlChildFacts True)) (snd (controlChildFacts True))

private
0 controlBirthOrdinal : Bool -> Nat -> Nat
controlBirthOrdinal _ Z = 0
controlBirthOrdinal crossed (S Z) = if crossed then 4 else 2
controlBirthOrdinal crossed (S (S Z)) = if crossed then 2 else 4
controlBirthOrdinal _ (S (S (S _))) = 0

private
0 controlRawBirthAt : (crossed : Bool) -> (actor, ordinal : Nat) ->
  rawInsertionNameAt Nat Void Bool Void (const Unit) ordinal (certifiedTrace (controlExecution crossed)) = Just actor ->
  ordinal = controlBirthOrdinal crossed actor
controlRawBirthAt False _ Z seen = case seen of Refl => Refl
controlRawBirthAt False _ (S Z) seen = case seen of Refl impossible
controlRawBirthAt False _ (S (S Z)) seen = case seen of Refl => Refl
controlRawBirthAt False _ (S (S (S Z))) seen = case seen of Refl impossible
controlRawBirthAt False _ (S (S (S (S Z)))) seen = case seen of Refl => Refl
controlRawBirthAt False _ (S (S (S (S (S Z))))) seen = case seen of Refl impossible
controlRawBirthAt False _ (S (S (S (S (S (S Z)))))) seen = case seen of Refl impossible
controlRawBirthAt False _ (S (S (S (S (S (S (S Z))))))) seen = case seen of Refl impossible
controlRawBirthAt False _ (S (S (S (S (S (S (S (S Z)))))))) seen = case seen of Refl impossible
controlRawBirthAt False _ (S (S (S (S (S (S (S (S (S later))))))))) seen = case seen of Refl impossible
controlRawBirthAt True _ Z seen = case seen of Refl => Refl
controlRawBirthAt True _ (S Z) seen = case seen of Refl impossible
controlRawBirthAt True _ (S (S Z)) seen = case seen of Refl => Refl
controlRawBirthAt True _ (S (S (S Z))) seen = case seen of Refl impossible
controlRawBirthAt True _ (S (S (S (S Z)))) seen = case seen of Refl => Refl
controlRawBirthAt True _ (S (S (S (S (S Z))))) seen = case seen of Refl impossible
controlRawBirthAt True _ (S (S (S (S (S (S Z)))))) seen = case seen of Refl impossible
controlRawBirthAt True _ (S (S (S (S (S (S (S Z))))))) seen = case seen of Refl impossible
controlRawBirthAt True _ (S (S (S (S (S (S (S (S Z)))))))) seen = case seen of Refl impossible
controlRawBirthAt True _ (S (S (S (S (S (S (S (S (S later))))))))) seen = case seen of Refl impossible

export
0 controlUniqueNames : (crossed : Bool) ->
  UniqueRawNameInsertions Nat Void Bool Void (const Unit) controlNames noKeys (certifiedTrace (controlExecution crossed))
controlUniqueNames crossed = MkUniqueRawNameInsertions
  (\n, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (controlRawBirthAt crossed n (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat Void Bool Void (const Unit) (certifiedTrace (controlExecution crossed))
        n leftParent leftComponent left))
      (sym (controlRawBirthAt crossed n (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat Void Bool Void (const Unit) (certifiedTrace (controlExecution crossed))
          n rightParent rightComponent right))))

||| In particular there is no production result for the exhibited pair,
||| regardless of the choice of historical or current name bijection.
export
0 controlConfluenceImpossible : (protocol : RegistrationProtocol Void (const Unit) Bool Void) ->
  (history : RegistrationGenerationBijection Nat) -> (names : NameBijection Nat) ->
  Not (ConfluenceResult Nat Void Bool Void (const Unit) protocol controlNames noKeys
    (certifiedTrace (controlExecution False)) (certifiedTrace (controlExecution True)) history names)
controlConfluenceImpossible protocol history names result =
  case exactRenamedAmbient (finalEndpointsEquivalent result) of Refl impossible

||| The substantive Definition-60 commutation in this example is independent
||| of what the parent calls to register/retire. Even a guarded registry map
||| (including all birth and retirement guards) commutes exactly with a map
||| of the ambient bit. These lifts also close under composition in their own
||| factors, so the argument covers all generated monoid elements, not just
||| callbacks at the two observed worlds.
export
0 registryAndBitCommute : {registry : Type} ->
  (changeRegistry : registry -> Maybe registry) -> (changeBit : Bool -> Bool) ->
  (bit : Bool) -> (state : registry) ->
  ((changeRegistry state >>= \next => Just (changeBit bit, next)) =
   (Just (changeBit bit) >>= \nextBit => map (\newRegistry => (nextBit, newRegistry)) (changeRegistry state)))
registryAndBitCommute changeRegistry changeBit bit state with (changeRegistry state)
  registryAndBitCommute changeRegistry changeBit bit state | Nothing = Refl
  registryAndBitCommute changeRegistry changeBit bit state | Just next = Refl
