module DGamma.CP5CanonicalCheckedWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe

import Decidable.Equality

%default total

||| Literal word and dictionary alignment for the same native edges.
public export
data CanonicalWord : (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, lastState : SystemState name key value world error} ->
  List (Action name key value world error) -> Transitions first lastState -> Type where
  WordEnd : CanonicalWord nameEq keyEq [] NoTransitions
  WordStep : {first, middle, lastState : SystemState name key value world error} ->
    (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, middle)) ->
    (rest : Transitions middle lastState) ->
    CanonicalWord nameEq keyEq actions rest ->
    CanonicalWord nameEq keyEq (action :: actions) (MoreTransitions {first} {middle} {finalState = lastState} (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) rest)

public export
record CanonicalWordRun (nameEq : DecEq name) (keyEq : DecEq key)
  (start : SystemState name key value world error) (actions : List (Action name key value world error)) where
  constructor MkCanonicalWordRun
  wordExecution : CertifiedActionTrace name key world error value nameEq keyEq start
  0 wordEvidence : CanonicalWord nameEq keyEq actions (certifiedTrace wordExecution)

public export
0 runCanonicalWord : (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (start : SystemState name key value world error) -> (actions : List (Action name key value world error)) ->
  Maybe (end : SystemState name key value world error ** tape : Transitions start end ** CanonicalWord nameEq keyEq actions tape)
runCanonicalWord nameEq keyEq start [] = Just (start ** NoTransitions ** WordEnd)
runCanonicalWord nameEq keyEq start (action :: actions)
  with (checkedApplyAction @{nameEq} @{keyEq} action start) proof fires
  runCanonicalWord nameEq keyEq start (action :: actions) | Nothing = Nothing
  runCanonicalWord nameEq keyEq start (action :: actions) | Just (tag, middle) =
    case runCanonicalWord nameEq keyEq middle actions of
      Nothing => Nothing
      Just (end ** rest ** evidence) => Just (end ** MoreTransitions (Fired nameEq keyEq action tag fires) rest **
        WordStep action tag fires rest evidence)

public export
0 checkCanonicalWord : (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (start : SystemState name key value world error) -> (actions : List (Action name key value world error)) ->
  Maybe (CanonicalWordRun nameEq keyEq start actions)
checkCanonicalWord nameEq keyEq start actions = case runCanonicalWord nameEq keyEq start actions of
  Nothing => Nothing
  Just (end ** tape ** evidence) => case checkTraceComponentsTotal nameEq keyEq tape of
    Nothing => Nothing
    Just totality => Just (MkCanonicalWordRun (MkCertifiedActionTrace end tape totality) evidence)

export
0 wordAligned : CanonicalWord nameEq keyEq actions tape -> AlignedTransitions name key world error value nameEq keyEq tape
wordAligned WordEnd = AlignedEnd
wordAligned (WordStep action tag checked rest evidence) = AlignedStep action tag checked rest (wordAligned evidence)

public export
0 WordLicenses : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actions : List (Action name key value world error)} ->
  (protocol : RegistrationProtocol key value world error) -> CanonicalWord nameEq keyEq actions tape -> Type
WordLicenses protocol WordEnd = Unit
WordLicenses {first} {nameEq} protocol (WordStep action tag checked rest evidence) =
  (RegistrationStepProvenance protocol nameEq action first, WordLicenses protocol evidence)

public export
noRecoveryLabel : Action name key value world error -> RuleTag -> Bool
noRecoveryLabel (LLeave _) _ = False
noRecoveryLabel (LDivert _) _ = False
noRecoveryLabel (LAdvance _) LDivertTag = False
noRecoveryLabel (LAdvance _) LRaiseTag = False
noRecoveryLabel _ _ = True

public export
0 wordNeverRecovers : CanonicalWord nameEq keyEq actions tape -> Bool
wordNeverRecovers WordEnd = True
wordNeverRecovers (WordStep action tag checked rest evidence) = noRecoveryLabel action tag && wordNeverRecovers evidence

private
0 notRecovery : (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, middle : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, middle)) ->
  noRecoveryLabel action tag = True -> Not (ParentRecoveryStep actor (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked))
notRecovery nameEq keyEq actor _ actualTag checked yes (ParentLeaves label) =
  absurd (trans (sym (cong (\a => noRecoveryLabel a actualTag) label)) yes)
notRecovery nameEq keyEq actor _ actualTag checked yes (ParentDivertsBefore label) =
  absurd (trans (sym (cong (\a => noRecoveryLabel a actualTag) label)) yes)
notRecovery nameEq keyEq actor _ _ checked yes (ParentDivertsAfter label tag) =
  absurd (trans (sym (cong2 noRecoveryLabel label tag)) yes)
notRecovery nameEq keyEq actor _ _ checked yes (ParentRaises label tag) =
  absurd (trans (sym (cong2 noRecoveryLabel label tag)) yes)

export
0 wordDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actions : List (Action name key value world error)} ->
  (protocol : RegistrationProtocol key value world error) -> (evidence : CanonicalWord nameEq keyEq actions tape) ->
  WordLicenses protocol evidence -> wordNeverRecovers evidence = True -> RegistrationDiscipline protocol nameEq tape
wordDiscipline protocol WordEnd _ _ = RegistrationDisciplineEnd
wordDiscipline {name} {key} {world} {error} {value} {first} {nameEq} {keyEq} protocol (WordStep action tag checked rest evidence) (license, licenses) safe =
  RegistrationDisciplineStep (Fired nameEq keyEq action tag checked) rest (addRetirement action license)
    (wordDiscipline protocol evidence licenses tailSafe)
  where
    0 tailSafe : wordNeverRecovers evidence = True
    tailSafe = boolAndRight (noRecoveryLabel action tag) (wordNeverRecovers evidence) safe

    0 noRecovery : {from, to : SystemState name key value world error} -> {trace : Transitions from to} ->
      {word : List (Action name key value world error)} -> (actor : name) -> (tail : CanonicalWord nameEq keyEq word trace) ->
      wordNeverRecovers tail = True -> NoParentRecovery actor trace
    noRecovery actor WordEnd _ = NoParentRecoveryEnd
    noRecovery actor (WordStep a t fires later words) allSafe =
      NoParentRecoveryStep (Fired nameEq keyEq a t fires) later
        (notRecovery nameEq keyEq actor a t fires (boolAndLeft (noRecoveryLabel a t) (wordNeverRecovers words) allSafe))
        (noRecovery actor words (boolAndRight (noRecoveryLabel a t) (wordNeverRecovers words) allSafe))

    0 addRetirement : (a : Action name key value world error) -> RegistrationStepProvenance protocol nameEq a first ->
      RegistrationStepDiscipline protocol nameEq a first rest
    addRetirement (OInsert n Root c) rank = rank
    addRetirement (OInsert n (ChildOf p) c) yielded = (yielded, ParentDoesNotRecover (noRecovery p evidence tailSafe))
    addRetirement (ORetire _) x = x
    addRetirement (ORemove _) x = x
    addRetirement (LBegin _) x = x
    addRetirement (LAdvance _) x = x
    addRetirement (LDivert _) x = x
    addRetirement (LLeave _) x = x
    addRetirement (LUnload _) x = x

export
0 licensesByOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actions : List (Action name key value world error)} ->
  (protocol : RegistrationProtocol key value world error) -> (evidence : CanonicalWord nameEq keyEq actions tape) ->
  ({before, after : SystemState name key value world error} -> (step : Transition before after) ->
    OccursIn step tape -> RegistrationStepProvenance protocol nameEq (transitionAction step) before) ->
  WordLicenses protocol evidence
licensesByOccurrence protocol WordEnd _ = ()
licensesByOccurrence {nameEq} {keyEq} protocol (WordStep action tag checked rest evidence) license =
  (license (Fired nameEq keyEq action tag checked) OccursHere,
   licensesByOccurrence protocol evidence (\step, later => license step (OccursLater later)))

public export
wordActionAt : Nat -> List (Action name key value world error) -> Maybe (Action name key value world error)
wordActionAt _ [] = Nothing
wordActionAt Z (action :: _) = Just action
wordActionAt (S next) (_ :: tail) = wordActionAt next tail

public export
0 wordSourceAt : {name, key, world, error : Type} -> {value : key -> Type} -> {first, end : SystemState name key value world error} -> Nat -> Transitions first end -> SystemState name key value world error
wordSourceAt {first} _ NoTransitions = first
wordSourceAt {first} Z (MoreTransitions _ _) = first
wordSourceAt (S next) (MoreTransitions _ tail) = wordSourceAt next tail

export
0 locateWordOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end, before, after : SystemState name key value world error} -> {tape : Transitions first end} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {word : List (Action name key value world error)} ->
  (step : Transition before after) -> OccursIn step tape -> CanonicalWord nameEq keyEq word tape ->
  (ordinal : Nat ** (wordActionAt ordinal word = Just (transitionAction step), wordSourceAt ordinal tape = before))
locateWordOccurrence _ OccursHere (WordStep _ _ _ _ _) = (Z ** (Refl, Refl))
locateWordOccurrence step (OccursLater later) (WordStep _ _ _ _ labels) =
  case locateWordOccurrence step later labels of
    (ordinal ** (observed, cut)) => (S ordinal ** (observed, cut))

public export
nonUnloadWord : List (Action name key value world error) -> Bool
nonUnloadWord [] = True
nonUnloadWord (LUnload _ :: _) = False
nonUnloadWord (_ :: tail) = nonUnloadWord tail

private
0 unloadTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> (tail : List (Action name key value world error)) ->
  nonUnloadWord (action :: tail) = True -> nonUnloadWord tail = True
unloadTail (LUnload _) _ Refl impossible
unloadTail (OInsert _ _ _) _ yes = yes
unloadTail (ORetire _) _ yes = yes
unloadTail (ORemove _) _ yes = yes
unloadTail (LBegin _) _ yes = yes
unloadTail (LAdvance _) _ yes = yes
unloadTail (LDivert _) _ yes = yes
unloadTail (LLeave _) _ yes = yes

export
0 wordNoUnload : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> CanonicalWord nameEq keyEq actions trace -> nonUnloadWord actions = True -> NoParentUnload actor trace
wordNoUnload actor WordEnd yes = NoParentUnloadEnd
wordNoUnload {nameEq} {keyEq} actor (WordStep {actions} action tag checked rest evidence) yes = NoParentUnloadStep
  (Fired nameEq keyEq action tag checked) rest
  (\label => void (absurd (trans (sym (cong (\a => nonUnloadWord (a :: actions)) label)) yes)))
  (wordNoUnload actor evidence (unloadTail action actions yes))

export
0 unloadAbsentAtOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {actor : name} -> {first, end, before, after : SystemState name key value world error} -> {trace : Transitions first end} ->
  (step : Transition before after) -> transitionAction step = LUnload actor -> NoParentUnload actor trace ->
  OccursIn step trace -> Void
unloadAbsentAtOccurrence step label (NoParentUnloadStep _ _ reject _) OccursHere = reject label
unloadAbsentAtOccurrence step label (NoParentUnloadStep _ _ _ tail) (OccursLater later) = unloadAbsentAtOccurrence step label tail later

export
0 disciplineFromOccurrences : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actions : List (Action name key value world error)} ->
  (protocol : RegistrationProtocol key value world error) -> (evidence : CanonicalWord nameEq keyEq actions tape) ->
  ({before, after : SystemState name key value world error} -> (step : Transition before after) ->
    OccursIn step tape -> RegistrationStepProvenance protocol nameEq (transitionAction step) before) ->
  wordNeverRecovers evidence = True -> RegistrationDiscipline protocol nameEq tape
disciplineFromOccurrences protocol evidence license safe = wordDiscipline protocol evidence
  (licensesByOccurrence protocol evidence license) safe

export
0 splitCanonicalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  (priorWord, laterWord : List (Action name key value world error)) -> CanonicalWord ne ke (priorWord ++ laterWord) trace ->
  (cut : SystemState name key value world error ** before : Transitions first cut ** after : Transitions cut end **
    (appendTransitions before after = trace, CanonicalWord ne ke priorWord before, CanonicalWord ne ke laterWord after))
splitCanonicalWord [] _ execution = (_ ** NoTransitions ** _ ** (Refl, WordEnd, execution))
splitCanonicalWord {ne} {ke} (head :: priorWord) laterWord (WordStep head tag checked rest next) =
  case splitCanonicalWord priorWord laterWord next of
    (cut ** before ** after ** (shape, prior, later)) =>
      (cut ** MoreTransitions (Fired ne ke head tag checked) before ** after **
        (cong (MoreTransitions (Fired ne ke head tag checked)) shape, WordStep head tag checked before prior, later))

public export
0 allNativeActions : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> Transitions first end -> List (Action name key value world error)
allNativeActions NoTransitions = []
allNativeActions (MoreTransitions step rest) = transitionAction step :: allNativeActions rest

export
0 canonicalActionsMatch : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {word : List (Action name key value world error)} ->
  CanonicalWord ne ke word trace -> allNativeActions trace = word
canonicalActionsMatch WordEnd = Refl
canonicalActionsMatch (WordStep action tag checked rest next) = cong (action ::) (canonicalActionsMatch next)

export
0 nativeActionsAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (later : Transitions cut end) ->
  allNativeActions (appendTransitions prior later) = allNativeActions prior ++ allNativeActions later
nativeActionsAppend NoTransitions _ = Refl
nativeActionsAppend (MoreTransitions step rest) later = cong (transitionAction step ::) (nativeActionsAppend rest later)

export
0 appendCanonicalWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> {left : Transitions first cut} -> {right : Transitions cut end} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {xs, ys : List (Action name key value world error)} ->
  CanonicalWord ne ke xs left -> CanonicalWord ne ke ys right -> CanonicalWord ne ke (xs ++ ys) (appendTransitions left right)
appendCanonicalWords WordEnd right = right
appendCanonicalWords {right} (WordStep action tag checked rest next) tail =
  WordStep action tag checked (appendTransitions rest right) (appendCanonicalWords next tail)

||| Native checked execution determinism for a fixed action word, independent
||| of proof terms attached to the individual fired transitions.
export
0 canonicalWordSameEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  {right : Transitions initial endR} -> {ne : DecEq name} -> {ke : DecEq key} -> {word : List (Action name key value world error)} ->
  CanonicalWord ne ke word left -> CanonicalWord ne ke word right -> endL = endR
canonicalWordSameEnd WordEnd right = case right of WordEnd => Refl
canonicalWordSameEnd (WordStep h tagL firedL restL nextL) right = case right of
  WordStep _ tagR firedR restR nextR => case justInjective (trans (sym firedL) firedR) of
    Refl => canonicalWordSameEnd nextL nextR

private
0 checkedWordRunExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions first end} ->
  (word : CanonicalWord ne ke actions trace) ->
  runCanonicalWord ne ke first actions = Just (end ** trace ** word)
checkedWordRunExact WordEnd = Refl
checkedWordRunExact {ne} {ke} {first} (WordStep action tag checked rest evidence)
  with (checkedApplyAction @{ne} @{ke} action first) proof observed
  checkedWordRunExact (WordStep action tag checked rest evidence) | Nothing =
    void (absurd checked)
  checkedWordRunExact (WordStep action tag Refl rest evidence) | Just (tag, _) =
    rewrite checkedWordRunExact evidence in Refl

private
0 allKeysTrue : (predicate : key -> Bool) -> (keys : List key) ->
  ((k : key) -> Elem k keys -> predicate k = True) -> allList predicate keys = True
allKeysTrue predicate [] _ = Refl
allKeysTrue predicate (head :: rest) exact = rewrite exact head Here in
  allKeysTrue predicate rest (\k, member => exact k (There member))

private
0 provisionFlag : (ke : DecEq key) -> (fiber : Fiber name key value world error) ->
  (isActive (fiberLifecycle fiber) = True -> ActiveFiberProvidesAll ke fiber) -> fiberTotalOnProvision @{ke} fiber = True
provisionFlag ke (MkFiber _ _ _ _ (Inactive _)) _ = Refl
provisionFlag ke (MkFiber _ _ _ _ (Reloading _ _ _)) _ = Refl
provisionFlag ke (MkFiber _ _ _ _ (Unloading _ _ _)) _ = Refl
provisionFlag ke (MkFiber component _ _ table (Active _ _)) exact =
  allKeysTrue (\k => isJust (lookupBinding @{ke} k (ownedValues table)))
    (dependencies (componentProvisions component)) (exact Refl)

private
0 boundaryFlag : (ne : DecEq name) -> (ke : DecEq key) ->
  {first, cut : SystemState name key value world error} -> (step : Transition first cut) ->
  TransitionComponentTotal ne ke step -> actorFiberTotalAt @{ne} @{ke} (actionOwner (transitionAction step)) cut = True
boundaryFlag ne ke {cut} step exact = see (lookupFiber @{ne} (actionOwner (transitionAction step)) (registry cut)) Refl
  where
    0 see : (found : Maybe (Fiber name key value world error)) ->
      lookupFiber @{ne} (actionOwner (transitionAction step)) (registry cut) = found ->
      actorFiberTotalAt @{ne} @{ke} (actionOwner (transitionAction step)) cut = True
    see Nothing found = rewrite found in Refl
    see (Just fiber) found = rewrite found in provisionFlag ke fiber (exact fiber found)

private
0 checkTotalAccepts : (ne : DecEq name) -> (ke : DecEq key) ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  TraceComponentsTotal ne ke tape ->
  (observed : TraceComponentsTotal ne ke tape ** checkTraceComponentsTotal ne ke tape = Just observed)
checkTotalAccepts ne ke TraceComponentsTotalEnd = (TraceComponentsTotalEnd ** Refl)
checkTotalAccepts ne ke (TraceComponentsTotalStep {middle} step tail boundary admitted)
  with (actorFiberTotalAt @{ne} @{ke} (actionOwner (transitionAction step)) middle) proof seen
  checkTotalAccepts ne ke (TraceComponentsTotalStep step tail boundary admitted) | False =
    void (absurd (trans (sym seen) (boundaryFlag ne ke step boundary)))
  checkTotalAccepts ne ke (TraceComponentsTotalStep step tail boundary admitted) | True =
    case checkTotalAccepts ne ke admitted of
      (_ ** exact) => rewrite exact in (_ ** Refl)

||| Rechecking a genuine native word with actual provision totality recovers
||| its very tape, not merely a (possibly different) successful evaluator run.
export
0 checkCanonicalWordAccepts : {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions first end} ->
  (word : CanonicalWord ne ke actions trace) -> TraceComponentsTotal ne ke trace ->
  (totality : TraceComponentsTotal ne ke trace **
    checkCanonicalWord ne ke first actions = Just (MkCanonicalWordRun (MkCertifiedActionTrace end trace totality) word))
checkCanonicalWordAccepts {ne} {ke} word admitted = case checkTotalAccepts ne ke admitted of
  (observed ** exact) => (observed ** (rewrite checkedWordRunExact word in rewrite exact in Refl))

||| No separate word execution is needed on the source side: alignment
||| records the checked rule at every occurrence of the native tape.
export
0 canonicalWordFromAligned : {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> AlignedTransitions name key world error value ne ke trace ->
  CanonicalWord ne ke (allNativeActions trace) trace
canonicalWordFromAligned AlignedEnd = WordEnd
canonicalWordFromAligned (AlignedStep action tag checked rest tail) =
  WordStep action tag checked rest (canonicalWordFromAligned tail)
