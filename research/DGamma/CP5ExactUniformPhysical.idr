module DGamma.CP5ExactUniformPhysical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactLegalCuts
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactSelectedEffects
import DGamma.CP5ExactPhysicalUndo
import DGamma.CP5ExactUndoReadback
import DGamma.CP5ExactUniformNative
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64AlignedEdge
import DGamma.CP5NativeCandidateIDs
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

0 firedDictionaries : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, after : SystemState name key value world error} -> {nl, nr : DecEq name} -> {kl, kr : DecEq key} ->
  {al, ar : Action name key value world error} -> {tl, tr : RuleTag} ->
  {0 cl : checkedApplyAction @{nl} @{kl} al before = Just (tl, after)} ->
  {0 cr : checkedApplyAction @{nr} @{kr} ar before = Just (tr, after)} ->
  Fired {before} {afterState = after} nl kl al tl cl = Fired {before} {afterState = after} nr kr ar tr cr -> (nl = nr, kl = kr)
firedDictionaries Refl = (Refl, Refl)

export
0 safeLocatedAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True -> bindings (registry initial) = [] ->
  NativeActionInclusion tape original -> (letter : L3R61Forward tape) ->
  ExactLegalAdvance ne ke original (forwardActor letter) (actionBeforeState (forwardOccurrence letter))
    (actionAfterState (forwardOccurrence letter)) (forwardComponent letter) (forwardStep letter) (forwardRest letter) (snd (l3r61Evaluated letter))
safeLocatedAdvance {name} {key} {world} {error} {value} {ne} {ke} {initial} word safe empty include
    (MkL3R61Forward names keys actor component view head tail at prior capture stamp) =
  case capture of
    L3R61Matched _ _ _ _ _ _ _ _ _ native =>
      case l3r64AlignedEdge ne ke (beforeActionOccurrence at) (locatedTransition at) (afterActionOccurrence at)
          (actionOccurrenceDecomposition at) aligned of
        (_ ** _ ** _ ** edge) => case firedDictionaries (trans (sym (nativeEdgeExact native)) edge) of
          (Refl, Refl) => MkExactLegalAdvance view prior (locatedTransition at) native Refl
            (liftExactLegalCut word safe empty include (fst (locatedPhysicalMove aligned at))) (include at)
    L3R61Landing _ _ _ _ _ _ _ _ _ _ edge => void (uninhabited (trans (sym (cong2 cursorSafeLabel
      (locatedAction at) (cong transitionTag edge))) (fst (cursorAtOccurrence word safe (literalCursorsEmpty ne initial empty)
        (locatedTransition at) (legalLocatedOccurrence at)))))
  where
    0 aligned : AlignedTransitions name key world error value ne ke tape
    aligned = wordAligned word

export
0 uniformPhysical : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True -> bindings (registry initial) = [] ->
  NativeActionInclusion tape original -> ExactPhysicalRealization ne ke tape stage effect
uniformPhysical {name} {key} {world} {error} {value} {ne} {initial} uniform word safe empty include =
  MkExactPhysicalRealization (encodeNative uniform) (\letter => paperStage (readOne letter)) (nativeFrame uniform)
    (\letter => readAdvance (readOne letter)) (\letter => readRecovery (readOne letter)) (\closing, _, _ => void (noClose closing))
  where
    0 readOne : (letter : L3R61Forward tape) -> ExactAdvanceReading {effect} (encodeNative uniform) (observeNative uniform)
      (decodeNative uniform) (representsCursor uniform) (forwardActor letter) (safeLocatedAdvance word safe empty include letter)
    readOne letter = nativeAdvance uniform (forwardActor letter) (safeLocatedAdvance word safe empty include letter)

    0 noClose : (closing : L3R60Unload tape) -> Void
    noClose closing = uninhabited (trans (sym (cong (\action => cursorSafeLabel action (transitionTag (locatedTransition (unloadAt closing))))
      (locatedAction (unloadAt closing)))) (fst (cursorAtOccurrence word safe (literalCursorsEmpty ne initial empty)
        (locatedTransition (unloadAt closing)) (legalLocatedOccurrence (unloadAt closing)))))

export
0 uniformPhysicalObservation : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  (word : CanonicalWord ne ke actions tape) -> (safe : cursorWordSafe word = True) -> (empty : bindings (registry initial) = []) ->
  (include : NativeActionInclusion tape original) -> ExactPhysicalObservation (uniformPhysical uniform word safe empty include)
uniformPhysicalObservation uniform word safe empty include = MkExactPhysicalObservation (observeNative uniform)
  (\reached => nativeReached uniform (liftExactLegalCut word safe empty include reached))
  (\letter => readForeignRow (nativeAdvance uniform (forwardActor letter) (safeLocatedAdvance word safe empty include letter)))

export
0 uniformPhysicalUndoReadback : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  (word : CanonicalWord ne ke actions tape) -> (safe : cursorWordSafe word = True) -> (empty : bindings (registry initial) = []) ->
  (include : NativeActionInclusion tape original) -> ExactUndoReadback (uniformPhysical uniform word safe empty include)
uniformPhysicalUndoReadback uniform word safe empty include = MkExactUndoReadback (decodeNative uniform)
  (\letter => readCapturedInverse (nativeAdvance uniform (forwardActor letter) (safeLocatedAdvance word safe empty include letter)))

0 sameMeaning : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {original : Transitions initial final} -> {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  {0 left, right : name} -> {0 codeL, codeR : ExactCursorCode key value world error} ->
  {0 l : stage left} -> {0 r : stage right} ->
  left = right -> codeL = codeR -> representsCursor uniform left codeL l -> representsCursor uniform right codeR r ->
  ((g : gamma) -> fst (effect left l g) = fst (effect right r g),
   (origin, probe : gamma) -> snd (effect left l origin) probe = snd (effect right r origin) probe)
sameMeaning uniform Refl Refl left right = cursorMeaning uniform _ _ _ _ left right

0 exactWordEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True -> bindings (registry initial) = [] ->
  NativeActionInclusion tape original -> ExactLegalCut ne ke original final
exactWordEnd {ne} {ke} {tape} word safe empty include = liftExactLegalCut word safe empty include
  (physicalPrefixReached tape NoTransitions (rightUnit tape) (wordAligned word))
  where
    0 rightUnit : {from, to : SystemState name key value world error} -> (path : Transitions from to) -> appendTransitions path NoTransitions = path
    rightUnit NoTransitions = Refl
    rightUnit (MoreTransitions next tail) = cong (MoreTransitions next) (rightUnit tail)

||| Both physical models are derived from the same uniform interpretation
||| on the literal source alphabet. Matched occurrence IDs transport only
||| membership; native cuts, captures and tags come from the actual checks.
export
0 uniformSelectedReadback : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR, originalEnd : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {original : Transitions initial originalEnd} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) -> (ids : NativeCandidateIDs ne ke left right) ->
  (safeL : cursorWordSafe (physicalWordL ids) = True) -> (safeR : cursorWordSafe (physicalWordR ids) = True) ->
  (empty : bindings (registry initial) = []) -> (include : NativeActionInclusion left original) ->
  (ml : ExactPhysicalRealization ne ke left stage effect ** mr : ExactPhysicalRealization ne ke right stage effect **
    (ExactSelectedRealization ml mr, ExactPairedUndo identityNameBijection ml mr))
uniformSelectedReadback {ke} {stage} {effect} uniform ids safeL safeR empty include =
  (ml ** mr ** (MkExactSelectedRealization
    (uniformPhysicalObservation uniform (physicalWordL ids) safeL empty include)
    (uniformPhysicalObservation uniform (physicalWordR ids) safeR empty (selectedActionInclusion ids include))
    (nativeLaws uniform) (nativeLaws uniform) forward Refl (\_ => MkEffectStateRelated Refl (\_ => Refl)),
    MkExactPairedUndo (uniformPhysicalUndoReadback uniform (physicalWordL ids) safeL empty include)
      (uniformPhysicalUndoReadback uniform (physicalWordR ids) safeR empty (selectedActionInclusion ids include))
      inverse (\_, _, _ => Refl)
      (nativeProbe uniform (exactWordEnd (physicalWordL ids) safeL empty include))))
  where
    0 ml : ExactPhysicalRealization ne ke left stage effect
    ml = uniformPhysical uniform (physicalWordL ids) safeL empty include

    0 mr : ExactPhysicalRealization ne ke right stage effect
    mr = uniformPhysical uniform (physicalWordR ids) safeR empty (selectedActionInclusion ids include)

    0 forward : ExactCursorCompatible identityNameBijection ml mr
    forward fl fr named code = fst (sameMeaning uniform named code
      (readCode (nativeAdvance uniform (forwardActor fl) (safeLocatedAdvance (physicalWordL ids) safeL empty include fl)))
      (readCode (nativeAdvance uniform (forwardActor fr) (safeLocatedAdvance (physicalWordR ids) safeR empty (selectedActionInclusion ids include) fr))))

    0 inverse : ExactCursorUndoCompatible identityNameBijection ml mr
    inverse fl fr named code = snd (sameMeaning uniform named code
      (readCode (nativeAdvance uniform (forwardActor fl) (safeLocatedAdvance (physicalWordL ids) safeL empty include fl)))
      (readCode (nativeAdvance uniform (forwardActor fr) (safeLocatedAdvance (physicalWordR ids) safeR empty (selectedActionInclusion ids include) fr))))

||| Interpretation of the literal cursor selected by uniformPhysical.
export
0 uniformPhysicalRepresents : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  (word : CanonicalWord ne ke actions tape) -> (safe : cursorWordSafe word = True) -> (empty : bindings (registry initial) = []) ->
  (include : NativeActionInclusion tape original) -> (head : L3R61Forward tape) ->
  representsCursor uniform (forwardActor head) (exactCursorCode head) (stageAtPhysical (uniformPhysical uniform word safe empty include) head)
uniformPhysicalRepresents uniform word safe empty include head =
  readCode (nativeAdvance uniform (forwardActor head) (safeLocatedAdvance word safe empty include head))

||| Encoding is shared by the same uniform interpretation on each tape.
export
0 uniformPhysicalEncoding : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  (word : CanonicalWord ne ke actions tape) -> (safe : cursorWordSafe word = True) -> (empty : bindings (registry initial) = []) ->
  (include : NativeActionInclusion tape original) -> (s : SystemState name key value world error) ->
  encodePhysical (uniformPhysical uniform word safe empty include) s = encodeNative uniform s
uniformPhysicalEncoding _ _ _ _ _ _ = Refl

||| The physical stored-undo adapter decodes the very same local probe.
export
0 uniformPhysicalUndoDecode : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, originalEnd : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (uniform : ExactUniformNative ne ke original stage effect) ->
  (word : CanonicalWord ne ke actions tape) -> (safe : cursorWordSafe word = True) -> (empty : bindings (registry initial) = []) ->
  (include : NativeActionInclusion tape original) -> (actor : name) -> (p : CoeffectSpec key) -> (g : gamma) ->
  decodeUndoLocal (uniformPhysicalUndoReadback uniform word safe empty include) actor p g = decodeNative uniform actor p g
uniformPhysicalUndoDecode _ _ _ _ _ _ _ _ = Refl
