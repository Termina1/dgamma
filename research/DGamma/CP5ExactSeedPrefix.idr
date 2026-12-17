module DGamma.CP5ExactSeedPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ReachedProjectionHead
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactPrefixInstalled
import DGamma.CP5ExactPrefixProjection
import DGamma.CP5ExactProjectedRows
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5ExactSeedProvision
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62Inventory
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native part of the inductive projected cut. The path consists of
||| actually checked moves from the original alphabet; it is not an
||| arbitrary state where a capability-dependent callback must run.
public export
record ExactSeedPrefix {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, cut, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect)
  (protocol : RegistrationProtocol key value world error)
  (withdrawn : List name) (suffix : Transitions cut last) (letters : List (L3R61Forward whole)) where
  constructor MkExactSeedPrefix
  seedCut : SystemState name key value world error
  seedTracePrefix : Transitions first seedCut
  seedPrefixActions : List (Action name key value world error)
  0 seedPrefixWord : CanonicalWord ne ke seedPrefixActions seedTracePrefix
  0 seedPrefixSafe : cursorWordSafe seedPrefixWord = True
  0 seedPrefixLicenses : WordLicenses protocol seedPrefixWord
  0 actualSeedCut : GuardLegalCut ne ke whole seedCut
  0 seedAlphabetInclusion : {action : Action name key value world error} ->
    LocatedActionOccurrence action seedTracePrefix -> LocatedActionOccurrence action whole
  0 seedPrefixTotal : TraceComponentsTotal ne ke seedTracePrefix
  seedSourceSite : Nat
  seedSlots : List (GuardSlot name key world error value)
  0 seedSlotLabels : map slotAction seedSlots = seedPrefixActions
  0 seedRetainedPrefix : {rest : List (GuardSlot name key world error value)} ->
    ReachedRetainedWord ne ke withdrawn seedSourceSite suffix rest -> ReachedRetainedWord ne ke withdrawn Z whole (seedSlots ++ rest)
  0 seedCutShape : ExactCutProjection ne withdrawn suffix seedCut
  0 seedCutWord : runExactLetters effect (keepExactOwners (exactFinalMask ne suffix)
    (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)) (encodePhysical model first) =
    encodePhysical model seedCut

||| The actual empty origin starts the projection, including its paper
||| kept-word invariant and native cursor shape.
export
0 exactSeedOrigin : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> {protocol : RegistrationProtocol key value world error} -> (withdrawn : List name) ->
  bindings (registry first) = [] -> ExactSeedPrefix model protocol withdrawn whole []
exactSeedOrigin {name} {key} {world} {error} {value} {ne} {first} {whole} model withdrawn empty =
  MkExactSeedPrefix first NoTransitions [] WordEnd Refl () GuardOrigin impossibleAtEmpty TraceComponentsTotalEnd 0 [] Refl id (\actor => readMissing first empty actor) Refl
  where
    0 impossibleAtEmpty : {action : Action name key value world error} ->
      LocatedActionOccurrence action (NoTransitions {state = first}) -> LocatedActionOccurrence action whole
    impossibleAtEmpty occurrence = void (noOccurrenceInEmpty (replace {p = OccursIn (locatedTransition occurrence)}
      (actionOccurrenceDecomposition occurrence) (l3r51OccursAfterAppend (beforeActionOccurrence occurrence)
        (MoreTransitions (locatedTransition occurrence) (afterActionOccurrence occurrence)) OccursHere)))

    0 readMissing : (s : SystemState name key value world error) -> bindings (registry s) = [] -> (actor : name) ->
      ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor (exactFinalMask ne whole actor)
        (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry s)) (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry s))
    readMissing (MkSystemState _ (MkCoeffectContext [] _)) _ _ = ExactBothMissing
    readMissing (MkSystemState _ (MkCoeffectContext (_ :: _) _)) Refl _ impossible

0 splitOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last, before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  (prior : Transitions first cut) -> (later : Transitions cut last) -> OccursIn edge (appendTransitions prior later) ->
  Either (OccursIn edge prior) (OccursIn edge later)
splitOccurrence NoTransitions later at = Right at
splitOccurrence (MoreTransitions _ tail) later OccursHere = Left OccursHere
splitOccurrence (MoreTransitions _ tail) later (OccursLater at) = case splitOccurrence tail later at of
  Left earlier => Left (OccursLater earlier)
  Right end => Right end

0 singleOccurrenceAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState, cut, next : SystemState name key value world error} ->
  (edge : Transition before afterState) -> (single : Transition cut next) -> OccursIn edge (MoreTransitions single NoTransitions) ->
  transitionAction edge = transitionAction single
singleOccurrenceAction _ _ OccursHere = Refl
singleOccurrenceAction _ _ (OccursLater none) = void (noOccurrenceInEmpty none)

0 alphabetSnoc : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, next, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {action : Action name key value world error} -> {tag : RuleTag} ->
  (prefixTape : Transitions first cut) -> ({act : Action name key value world error} ->
    LocatedActionOccurrence act prefixTape -> LocatedActionOccurrence act whole) ->
  (checked : checkedApplyAction @{ne} @{ke} action cut = Just (tag, next)) ->
  LocatedActionOccurrence action whole ->
  {act : Action name key value world error} ->
  LocatedActionOccurrence act (appendTransitions prefixTape (MoreTransitions (Fired ne ke action tag checked) NoTransitions)) ->
  LocatedActionOccurrence act whole
alphabetSnoc {whole} {ne} {ke} {action} {tag} {cut} {next} prefixTape earlier checked original {act} newer =
  case splitOccurrence prefixTape (MoreTransitions (Fired {before = cut} {afterState = next} ne ke action tag checked) NoTransitions)
    (replace {p = OccursIn (locatedTransition newer)} (actionOccurrenceDecomposition newer)
      (l3r51OccursAfterAppend (beforeActionOccurrence newer)
        (MoreTransitions (locatedTransition newer) (afterActionOccurrence newer)) OccursHere)) of
    Left inside => earlier (replace {p = \label => LocatedActionOccurrence label prefixTape} (locatedAction newer)
      (occursInGivesLocatedAction (locatedTransition newer) prefixTape inside))
    Right here => replace {p = \label => LocatedActionOccurrence label whole}
      (trans (sym (singleOccurrenceAction (locatedTransition newer) (Fired {before = cut} {afterState = next} ne ke action tag checked) here))
        (locatedAction newer)) original

0 guardSourceOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, next, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {action : Action name key value world error} -> {tag : RuleTag} ->
  GuardLegalMove ne ke whole action tag cut next -> LocatedActionOccurrence action whole
guardSourceOccurrence {whole} {ne} {ke} {action} {tag} (CheckedGuardMove {original} occurs _) =
  occursInGivesLocatedAction (Fired ne ke action tag original) whole occurs

0 appendSeedWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> {left : Transitions first cut} -> {right : Transitions cut end} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {xs, ys : List (Action name key value world error)} ->
  CanonicalWord ne ke xs left -> CanonicalWord ne ke ys right -> CanonicalWord ne ke (xs ++ ys) (appendTransitions left right)
appendSeedWords WordEnd right = right
appendSeedWords {right} (WordStep action tag checked rest next) tail =
  WordStep action tag checked (appendTransitions rest right) (appendSeedWords next tail)

0 appendSeedLicenses : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> {left : Transitions first cut} -> {right : Transitions cut end} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {xs, ys : List (Action name key value world error)} ->
  (protocol : RegistrationProtocol key value world error) -> (ls : CanonicalWord ne ke xs left) -> (rs : CanonicalWord ne ke ys right) ->
  WordLicenses protocol ls -> WordLicenses protocol rs -> WordLicenses protocol (appendSeedWords ls rs)
appendSeedLicenses protocol WordEnd rs _ right = right
appendSeedLicenses protocol (WordStep _ _ _ _ next) rs (here, tail) right =
  (here, appendSeedLicenses protocol next rs tail right)

0 exactSafeSnoc : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, next : SystemState name key value world error} ->
  {prefixTape : Transitions first cut} -> {actions : List (Action name key value world error)} ->
  (pre : CanonicalWord ne ke actions prefixTape) -> cursorWordSafe pre = True ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action cut = Just (tag, next)) -> cursorSafeLabel action tag = True ->
  cursorWordSafe (appendSeedWords pre (WordStep action tag checked NoTransitions WordEnd)) = True
exactSafeSnoc WordEnd _ action tag checked safe = rewrite safe in Refl
exactSafeSnoc (WordStep current currentTag fired later more) safe action tag checked nextSafe =
  rewrite boolAndLeft (cursorSafeLabel current currentTag) (cursorWordSafe more) safe in
  exactSafeSnoc more (boolAndRight (cursorSafeLabel current currentTag) (cursorWordSafe more) safe) action tag checked nextSafe

0 retainedTakeSnoc : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
  {first, cut, next, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {edge : Transition cut next} -> {suffix : Transitions next last} ->
  (prior : List (GuardSlot name key world error value)) ->
  ({rest : List (GuardSlot name key world error value)} -> ReachedRetainedWord ne ke withdrawn site (MoreTransitions edge suffix) rest ->
    ReachedRetainedWord ne ke withdrawn Z whole (prior ++ rest)) ->
  KeepsNativeHead ne ke withdrawn suffix (transitionAction edge) ->
  {rest : List (GuardSlot name key world error value)} -> ReachedRetainedWord ne ke withdrawn (S site) suffix rest ->
  ReachedRetainedWord ne ke withdrawn Z whole ((prior ++ [reachedSlot ne site cut (transitionAction edge)]) ++ rest)
retainedTakeSnoc {ne} {ke} {withdrawn} {site} {cut} {whole} {edge} prior wrap kept {rest} later =
  replace {p = ReachedRetainedWord ne ke withdrawn Z whole}
    (appendAssociative prior [reachedSlot ne site cut (transitionAction edge)] rest)
    (wrap (RetainedTake kept later))

||| When the original suffix is exhausted the exact retained source
||| chronology is authenticated by the literal native retention relation.
export
0 exactSeedRetainedWord : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke whole stage effect} -> {protocol : RegistrationProtocol key value world error} -> {withdrawn : List name} ->
  (seed : ExactSeedPrefix model protocol withdrawn (NoTransitions {state = last}) letters) ->
  ReachedRetainedWord ne ke withdrawn Z whole (seedSlots seed)
exactSeedRetainedWord {ne} {ke} {withdrawn} {whole} seed =
  replace {p = ReachedRetainedWord ne ke withdrawn Z whole} (appendNilRightNeutral (seedSlots seed)) (seedRetainedPrefix seed RetainedEnd)

0 appendSeedTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, next : SystemState name key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  (tape : Transitions first cut) -> (edge : Transition cut next) ->
  TraceComponentsTotal ne ke tape -> TransitionComponentTotal ne ke edge ->
  TraceComponentsTotal ne ke (appendTransitions tape (MoreTransitions edge NoTransitions))
appendSeedTotal NoTransitions edge TraceComponentsTotalEnd last = TraceComponentsTotalStep edge NoTransitions last TraceComponentsTotalEnd
appendSeedTotal (MoreTransitions head rest) edge (TraceComponentsTotalStep _ _ now future) last =
  TraceComponentsTotalStep head (appendTransitions rest (MoreTransitions edge NoTransitions)) now (appendSeedTotal rest edge future last)

||| Extend by an exact effect-neutral native edge. Its semantic neutrality
||| is read at the reached projected cut (e.g. actual empty Remove), never
||| from the corresponding historical reset map on arbitrary tables.
export
0 exactSeedFrameKeep : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, middle, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> {protocol : RegistrationProtocol key value world error} -> {withdrawn : List name} ->
  AlignedTransitions name key world error value ne ke whole -> L3R61PrefixPlan ne ke whole physical letters ->
  (edge : Transition cut middle) -> (rest : Transitions middle last) ->
  (previous : ExactSeedPrefix model protocol withdrawn (MoreTransitions edge rest) letters) ->
  (next : SystemState name key value world error) ->
  (0 verified : GuardLegalMove ne ke whole (transitionAction edge) (transitionTag edge) (seedCut previous) next) ->
  cursorSafeLabel (transitionAction edge) (transitionTag edge) = True ->
  KeepsNativeHead ne ke withdrawn rest (transitionAction edge) ->
  RegistrationStepProvenance protocol ne (transitionAction edge) (seedCut previous) -> ExactCutProjection ne withdrawn rest next ->
  EffectStateRelated ke (projectEffectState @{ne} (seedCut previous)) (projectEffectState @{ne} next) ->
  (runExactLetters effect (keepExactOwners (exactFinalMask ne rest)
    (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)) (encodePhysical model first) = encodePhysical model next ->
    SeedActorProvides ne ke (actionOwner (transitionAction edge)) next) ->
  ExactSeedPrefix model protocol withdrawn rest letters
exactSeedFrameKeep {ne} {ke} {first} {cut} {letters} {stage} {effect} model {protocol} aligned plan edge rest prev next
    verified@(CheckedGuardMove _ checked) safe retained license controls unchanged totalAt =
  let 0 readback = exactMaskFrame effect (exactFinalMask ne (MoreTransitions edge rest)) (exactFinalMask ne rest)
        (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)
        (exactPlanMaskStable (encodePhysical model) (stageAtPhysical model) aligned plan edge rest)
        (encodePhysical model first) (encodePhysical model (seedCut prev)) (encodePhysical model next)
        (seedCutWord prev) (physicalFrame model unchanged) in
  MkExactSeedPrefix next (appendTransitions (seedTracePrefix prev)
     (MoreTransitions (Fired ne ke (transitionAction edge) (transitionTag edge) checked) NoTransitions))
    (seedPrefixActions prev ++ [transitionAction edge])
    (appendSeedWords (seedPrefixWord prev) (WordStep (transitionAction edge) (transitionTag edge) checked NoTransitions WordEnd))
    (exactSafeSnoc (seedPrefixWord prev) (seedPrefixSafe prev) (transitionAction edge) (transitionTag edge) checked safe)
    (appendSeedLicenses protocol (seedPrefixWord prev)
      (WordStep (transitionAction edge) (transitionTag edge) checked NoTransitions WordEnd) (seedPrefixLicenses prev) (license, ()))
    (GuardReached (actualSeedCut prev) verified)
    (alphabetSnoc (seedTracePrefix prev) (seedAlphabetInclusion prev) checked (guardSourceOccurrence verified))
    (appendSeedTotal (seedTracePrefix prev) (Fired ne ke (transitionAction edge) (transitionTag edge) checked) (seedPrefixTotal prev) (totalAt readback))
    (S (seedSourceSite prev)) (seedSlots prev ++ [reachedSlot ne (seedSourceSite prev) cut (transitionAction edge)])
    (trans (mapAppend slotAction (seedSlots prev) [reachedSlot ne (seedSourceSite prev) cut (transitionAction edge)])
      (cong (++ [transitionAction edge]) (seedSlotLabels prev)))
    (retainedTakeSnoc {edge} (seedSlots prev) (seedRetainedPrefix prev) retained) controls readback

||| A discarded effect-neutral edge advances only the source suffix.
export
0 exactSeedFrameSkip : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, middle, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> {protocol : RegistrationProtocol key value world error} -> {withdrawn : List name} ->
  AlignedTransitions name key world error value ne ke whole -> L3R61PrefixPlan ne ke whole physical letters ->
  (edge : Transition cut middle) -> (rest : Transitions middle last) ->
  (previous : ExactSeedPrefix model protocol withdrawn (MoreTransitions edge rest) letters) ->
  Not (KeepsNativeHead ne ke withdrawn rest (transitionAction edge)) ->
  ExactCutProjection ne withdrawn rest (seedCut previous) -> ExactSeedPrefix model protocol withdrawn rest letters
exactSeedFrameSkip {ne} {first} {letters} {stage} {effect} model aligned plan edge rest prev omitted controls =
  MkExactSeedPrefix (seedCut prev) (seedTracePrefix prev) (seedPrefixActions prev) (seedPrefixWord prev) (seedPrefixSafe prev) (seedPrefixLicenses prev)
    (actualSeedCut prev) (seedAlphabetInclusion prev) (seedPrefixTotal prev)
    (S (seedSourceSite prev)) (seedSlots prev) (seedSlotLabels prev)
    (\later => seedRetainedPrefix prev (RetainedSkip omitted later)) controls
    (exactMaskFrame effect (exactFinalMask ne (MoreTransitions edge rest)) (exactFinalMask ne rest)
      (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)
      (exactPlanMaskStable (encodePhysical model) (stageAtPhysical model) aligned plan edge rest)
      (encodePhysical model first) (encodePhysical model (seedCut prev)) (encodePhysical model (seedCut prev)) (seedCutWord prev) Refl)

||| A nonempty retained head contributes its one exact paper forward.
||| Its newly checked native application provides only that single readback.
export
0 exactSeedAdvanceKeep : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> {protocol : RegistrationProtocol key value world error} -> {withdrawn : List name} ->
  AlignedTransitions name key world error value ne ke whole -> (label : L3R61Forward whole) ->
  L3R61PrefixPlan ne ke whole (beforeActionOccurrence (forwardOccurrence label)) letters ->
  (rest : Transitions (actionAfterState (forwardOccurrence label)) last) ->
  (previous : ExactSeedPrefix model protocol withdrawn (MoreTransitions (locatedTransition (forwardOccurrence label)) rest) letters) ->
  KeepsNativeHead ne ke withdrawn rest (transitionAction (locatedTransition (forwardOccurrence label))) ->
  exactFinalMask ne rest (forwardActor label) = True -> (next : SystemState name key value world error) ->
  (0 verified : GuardLegalMove ne ke whole (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) (seedCut previous) next) ->
  cursorSafeLabel {name} {key} {world} {error} {value} (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) = True ->
  ExactCutProjection ne withdrawn rest next ->
  letterForward effect (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model) label)
    (encodePhysical model (seedCut previous)) = encodePhysical model next ->
  (runExactLetters effect (keepExactOwners (exactFinalMask ne rest)
    (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) (letters ++ [label]))) (encodePhysical model first) = encodePhysical model next ->
    SeedActorProvides ne ke (forwardActor label) next) ->
  ExactSeedPrefix model protocol withdrawn rest (letters ++ [label])
exactSeedAdvanceKeep {ne} {ke} {first} {letters} {stage} {effect} model {protocol} aligned label plan rest prev retained kept next
    verified@(CheckedGuardMove _ checked) safe controls reads totalAt =
  let 0 readback = (trans (cong (\w => runExactLetters effect (keepExactOwners (exactFinalMask ne rest) w) (encodePhysical model first))
                (mapAppend (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters [label]))
                (exactMaskAdvanceKeep effect (exactFinalMask ne (MoreTransitions (locatedTransition (forwardOccurrence label)) rest)) (exactFinalMask ne rest)
                  (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)
                  (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model) label)
                  (exactPlanMaskStable (encodePhysical model) (stageAtPhysical model) aligned plan (locatedTransition (forwardOccurrence label)) rest) kept
                  (encodePhysical model first) (encodePhysical model (seedCut prev)) (encodePhysical model next) (seedCutWord prev) reads)) in
  MkExactSeedPrefix next (appendTransitions (seedTracePrefix prev)
     (MoreTransitions (Fired ne ke (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) checked) NoTransitions))
    (seedPrefixActions prev ++ [LAdvance (forwardActor label)])
    (appendSeedWords (seedPrefixWord prev) (WordStep (LAdvance (forwardActor label))
      (transitionTag (locatedTransition (forwardOccurrence label))) checked NoTransitions WordEnd))
    (exactSafeSnoc (seedPrefixWord prev) (seedPrefixSafe prev) (LAdvance (forwardActor label))
      (transitionTag (locatedTransition (forwardOccurrence label))) checked safe)
    (appendSeedLicenses protocol (seedPrefixWord prev) (WordStep (LAdvance (forwardActor label))
      (transitionTag (locatedTransition (forwardOccurrence label))) checked NoTransitions WordEnd) (seedPrefixLicenses prev) ((), ()))
    (GuardReached (actualSeedCut prev) verified)
    (alphabetSnoc (seedTracePrefix prev) (seedAlphabetInclusion prev) checked (guardSourceOccurrence verified))
    (appendSeedTotal (seedTracePrefix prev) (Fired ne ke (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) checked)
      (seedPrefixTotal prev) (totalAt readback))
    (S (seedSourceSite prev)) (seedSlots prev ++ [reachedSlot ne (seedSourceSite prev) (actionBeforeState (forwardOccurrence label))
      (transitionAction (locatedTransition (forwardOccurrence label)))])
    (trans (mapAppend slotAction (seedSlots prev) [reachedSlot ne (seedSourceSite prev) (actionBeforeState (forwardOccurrence label))
        (transitionAction (locatedTransition (forwardOccurrence label)))])
      (cong2 (++) (seedSlotLabels prev) (cong (\action => [action]) (locatedAction (forwardOccurrence label)))))
    (retainedTakeSnoc {edge = locatedTransition (forwardOccurrence label)} (seedSlots prev) (seedRetainedPrefix prev) retained) controls
    readback

||| An actual successful head of a temporary episode can be ignored in
||| the projected seed. Its letter remains in the source prefix plan only.
export
0 exactSeedAdvanceSkip : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> {protocol : RegistrationProtocol key value world error} -> {withdrawn : List name} ->
  AlignedTransitions name key world error value ne ke whole -> (label : L3R61Forward whole) ->
  L3R61PrefixPlan ne ke whole (beforeActionOccurrence (forwardOccurrence label)) letters ->
  (rest : Transitions (actionAfterState (forwardOccurrence label)) last) ->
  (previous : ExactSeedPrefix model protocol withdrawn (MoreTransitions (locatedTransition (forwardOccurrence label)) rest) letters) ->
  Not (KeepsNativeHead ne ke withdrawn rest (transitionAction (locatedTransition (forwardOccurrence label)))) ->
  exactFinalMask ne rest (forwardActor label) = False -> ExactCutProjection ne withdrawn rest (seedCut previous) ->
  ExactSeedPrefix model protocol withdrawn rest (letters ++ [label])
exactSeedAdvanceSkip {ne} {first} {letters} {stage} {effect} model aligned label plan rest prev omitted dropped controls =
  MkExactSeedPrefix (seedCut prev) (seedTracePrefix prev) (seedPrefixActions prev) (seedPrefixWord prev) (seedPrefixSafe prev) (seedPrefixLicenses prev)
    (actualSeedCut prev) (seedAlphabetInclusion prev) (seedPrefixTotal prev)
    (S (seedSourceSite prev)) (seedSlots prev) (seedSlotLabels prev)
    (\later => seedRetainedPrefix prev (RetainedSkip omitted later)) controls
    (trans (cong (\w => runExactLetters effect (keepExactOwners (exactFinalMask ne rest) w) (encodePhysical model first))
      (mapAppend (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters [label]))
      (exactMaskAdvanceDrop effect (exactFinalMask ne (MoreTransitions (locatedTransition (forwardOccurrence label)) rest)) (exactFinalMask ne rest)
        (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)
        (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model) label)
        (exactPlanMaskStable (encodePhysical model) (stageAtPhysical model) aligned plan (locatedTransition (forwardOccurrence label)) rest) dropped
        (encodePhysical model first) (encodePhysical model (seedCut prev)) (seedCutWord prev)))

0 exactRightPartMember : {name, gamma : Type} -> {stage : name -> Type} ->
  {actor : name} -> {word, selected, complement : List (ExactLetter name gamma stage)} ->
  ExactOwnerPartition actor word selected complement -> {x : ExactLetter name gamma stage} -> Elem x complement -> Elem x word
exactRightPartMember ExactPartitionNil at = absurd at
exactRightPartMember (ExactPartitionOwn _ tail) at = There (exactRightPartMember tail at)
exactRightPartMember (ExactPartitionOther _ _) Here = Here
exactRightPartMember (ExactPartitionOther _ tail) (There later) = There (exactRightPartMember tail later)

||| Omit an actual closing edge. Its closed captured episode is absent from
||| the projected prefix already, including when its natives interleaved.
export
0 exactSeedCloseSkip : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {letters, selected, complement : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> {protocol : RegistrationProtocol key value world error} -> {withdrawn : List name} ->
  AlignedTransitions name key world error value ne ke whole -> (closing : L3R60Unload whole) ->
  L3R61PrefixPlan ne ke whole (beforeActionOccurrence (unloadAt closing)) letters ->
  (rest : Transitions (actionAfterState (unloadAt closing)) last) ->
  L3R61Partition (unloadActor closing) letters selected complement ->
  (previous : ExactSeedPrefix model protocol withdrawn (MoreTransitions (locatedTransition (unloadAt closing)) rest) letters) ->
  installedAt @{ne} (unloadActor closing) (actionAfterState (unloadAt closing)) = False ->
  ExactCutProjection ne withdrawn rest (seedCut previous) -> ExactSeedPrefix model protocol withdrawn rest complement
exactSeedCloseSkip {ne} {first} {letters} {stage} {effect} model aligned closing plan rest partitioned prev stopped controls =
  MkExactSeedPrefix (seedCut prev) (seedTracePrefix prev) (seedPrefixActions prev) (seedPrefixWord prev) (seedPrefixSafe prev) (seedPrefixLicenses prev)
    (actualSeedCut prev) (seedAlphabetInclusion prev) (seedPrefixTotal prev)
    (S (seedSourceSite prev)) (seedSlots prev) (seedSlotLabels prev)
    (\later => seedRetainedPrefix prev (RetainedSkip (replace {p = \action => Not (KeepsNativeHead ne ke withdrawn rest action)} (sym (locatedAction (unloadAt closing))) id) later)) controls
    (exactMaskDropClose effect (exactFinalMask ne (MoreTransitions (locatedTransition (unloadAt closing)) rest)) (exactFinalMask ne rest)
      (exactMaskClosing ne (unloadActor closing) (locatedTransition (unloadAt closing)) rest stopped)
      (exactPhysicalPartition (encodePhysical model) (stageAtPhysical model) partitioned)
      (\letter, member => exactPlanMaskStable (encodePhysical model) (stageAtPhysical model) aligned plan (locatedTransition (unloadAt closing)) rest
        letter (exactRightPartMember (exactPhysicalPartition (encodePhysical model) (stageAtPhysical model) partitioned) member))
      (encodePhysical model first) (encodePhysical model (seedCut prev)) (seedCutWord prev))

