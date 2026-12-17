module DGamma.CP5ExactGuardLegal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5Def19GuardReadback
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Def. 17/60: `stage` enumerates the paper continuation closure of each
||| inserted iterator. There is no constructor for a historical host edit.
public export
data ExactIteratorWord : (gamma, stage : Type) -> Type where
  ExactIdentity : {0 gamma, stage : Type} -> ExactIteratorWord gamma stage
  ExactForward : {0 gamma, stage : Type} -> stage -> ExactIteratorWord gamma stage
  ExactInverse : {0 gamma, stage : Type} -> stage -> gamma -> ExactIteratorWord gamma stage
  ExactCompose : {0 gamma, stage : Type} ->
    ExactIteratorWord gamma stage -> ExactIteratorWord gamma stage -> ExactIteratorWord gamma stage

public export
runExactIteratorWord : {0 gamma, stage : Type} ->
  (stage -> EffFn gamma) -> ExactIteratorWord gamma stage -> gamma -> gamma
runExactIteratorWord effect ExactIdentity = id
runExactIteratorWord effect (ExactForward stage) = fst . effect stage
runExactIteratorWord effect (ExactInverse stage origin) = snd (effect stage origin)
runExactIteratorWord effect (ExactCompose after before) =
  runExactIteratorWord effect after . runExactIteratorWord effect before

||| (18) compares exact, entire Γ outputs. Quantifying (19) over all ordered
||| distinct pairs supplies both inverse-stability directions. No hypothesis
||| of an inert or unit ambient state occurs in either law.
public export
record ExactIteratorPairwise (name, gamma : Type) (stage : name -> Type)
  (effect : (actor : name) -> stage actor -> EffFn gamma) where
  constructor MkExactIteratorPairwise
  0 exactWordCommute : (left, right : name) -> Not (left = right) ->
    (f : ExactIteratorWord gamma (stage left)) -> (g : ExactIteratorWord gamma (stage right)) ->
    (s : gamma) -> runExactIteratorWord (effect right) g (runExactIteratorWord (effect left) f s) =
      runExactIteratorWord (effect left) f (runExactIteratorWord (effect right) g s)
  0 exactStageStable : (actor, other : name) -> Not (actor = other) ->
    (current : stage actor) -> (word : ExactIteratorWord gamma (stage other)) ->
    (s, x : gamma) -> snd (effect actor current (runExactIteratorWord (effect other) word s)) x =
      snd (effect actor current s) x

||| Native realization is expressed by the exact forward output, continuation
||| and one reached application of the yielded inverse. This is a readback
||| of a single yield, not a law comparing two native executions.
public export
data ExactYieldAt :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (keyEq : DecEq key) -> (probe, forward, restored : EffectState name key value world) ->
  IteratorContinuation key value world error -> Maybe (IteratorStageOutcome name key value world error) -> Type where
  ReadExactYield :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 keyEq : DecEq key} -> {0 probe, forward, restored, nativeForward, nativeRestored : EffectState name key value world} ->
    {0 undo : PartialEffectMap name key value world} -> {0 rest : IteratorContinuation key value world error} ->
    (0 readForward : EffectStateRelated keyEq nativeForward forward) ->
    (0 undoRan : undo probe = Just nativeRestored) ->
    (0 readInverse : EffectStateRelated keyEq nativeRestored restored) ->
    ExactYieldAt keyEq probe forward restored rest (Just (IteratorYielded nativeForward undo rest))

||| Interpretation of paper maps in the native calculus, checked only at
||| legal cuts. `moveWord` depends on the actor's current row; a foreign
||| native edge frames that row, so a square uses the same word on opposite
||| sides. A Table-1 control edit is modeled by the identity at its legal
||| cut, never by an arbitrary-origin O-Insert/O-Remove reset.
public export
record ExactGuardRealization {name, key, world, error, gamma : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {0 initial, final : SystemState name key value world error}
  (source : Transitions initial final) (stage : name -> Type)
  (effect : (actor : name) -> stage actor -> EffFn gamma) where
  constructor MkExactGuardRealization
  encodeCut : SystemState name key value world error -> gamma
  observeGamma : gamma -> EffectState name key value world
  moveWord : (action : Action name key value world error) -> RuleTag ->
    Maybe (Fiber name key value world error) -> ExactIteratorWord gamma (stage (actionOwner action))
  0 readCut : {0 s : SystemState name key value world error} ->
    GuardLegalCut nameEq keyEq source s ->
    EffectStateRelated keyEq (projectEffectState @{nameEq} s) (observeGamma (encodeCut s))
  0 readMove : {0 s, t : SystemState name key value world error} ->
    {0 action : Action name key value world error} -> {0 tag : RuleTag} ->
    GuardLegalCut nameEq keyEq source s -> GuardLegalMove nameEq keyEq source action tag s t ->
    runExactIteratorWord (effect (actionOwner action))
      (moveWord action tag (lookupFiber @{nameEq} (actionOwner action) (registry s))) (encodeCut s) = encodeCut t
  0 readCursor : {0 s, t, probe, advanced, advancedMoved : SystemState name key value world error} ->
    {0 actor : name} -> {0 component : Component key value world error} ->
    {0 view : View name (dependencies (componentDependencies component))} ->
    {0 head : StepEffect key value world error (dependencies (componentDependencies component))
      (componentProvisions component)} ->
    {0 tail : List (StepEffect key value world error (dependencies (componentDependencies component))
      (componentProvisions component))} -> {0 tag : RuleTag} ->
    GuardLegalCut nameEq keyEq source s -> GuardLegalCut nameEq keyEq source t ->
    GuardLegalCut nameEq keyEq source probe ->
    GuardLegalMove nameEq keyEq source (LAdvance actor) tag s advanced ->
    GuardLegalMove nameEq keyEq source (LAdvance actor) tag t advancedMoved ->
    GuardLiveCursor nameEq actor component view head tail s ->
    GuardLiveCursor nameEq actor component view head tail t ->
    (selected : stage actor **
      (ExactYieldAt keyEq (projectEffectState @{nameEq} probe)
        (observeGamma (fst (effect actor selected (encodeCut s))))
        (observeGamma (snd (effect actor selected (encodeCut s)) (encodeCut probe)))
        (MkIteratorContinuation tail)
        (iteratorStageOutcomeComponentData nameEq keyEq actor component view head tail (projectEffectState @{nameEq} s)),
       ExactYieldAt keyEq (projectEffectState @{nameEq} probe)
        (observeGamma (fst (effect actor selected (encodeCut t))))
        (observeGamma (snd (effect actor selected (encodeCut t)) (encodeCut probe)))
        (MkIteratorContinuation tail)
        (iteratorStageOutcomeComponentData nameEq keyEq actor component view head tail (projectEffectState @{nameEq} t))))

0 samePaperUndo : {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {probe, movedForward, origForward, movedRestored, origRestored : EffectState name key value world} ->
  {continuation : IteratorContinuation key value world error} ->
  {left, right : Maybe (IteratorStageOutcome name key value world error)} ->
  movedRestored = origRestored ->
  ExactYieldAt keyEq probe movedForward movedRestored continuation left ->
  ExactYieldAt keyEq probe origForward origRestored continuation right ->
  YieldAgreementAt keyEq probe left right
samePaperUndo {keyEq} Refl (ReadExactYield _ movedRan moved) (ReadExactYield _ originalRan original) =
  GuardBothYielded Refl (rewrite movedRan in rewrite originalRan in
    PartialDefined (MkEffectStateRelated (trans (ambientExact moved) (sym (ambientExact original)))
      (\n => trans (tablesExact moved n) (sym (tablesExact original n)))))

0 sameWordAcrossForeign :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {stage : name -> Type} ->
  {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {0 initial, final : SystemState name key value world error} -> {0 source : Transitions initial final} ->
  (realization : ExactGuardRealization nameEq keyEq source stage effect) ->
  {0 s, t : SystemState name key value world error} ->
  (own : Action name key value world error) -> (tag : RuleTag) ->
  {0 other : Action name key value world error} -> {0 otherTag : RuleTag} ->
  Not (actionOwner own = actionOwner other) -> GuardLegalMove nameEq keyEq source other otherTag s t ->
  moveWord realization own tag (lookupFiber @{nameEq} (actionOwner own) (registry t)) =
  moveWord realization own tag (lookupFiber @{nameEq} (actionOwner own) (registry s))
sameWordAcrossForeign {nameEq} {keyEq} {s} {t} realization own tag {other} {otherTag} distinct
    (CheckedGuardMove _ checked) = cong (moveWord realization own tag)
  (l3r48CheckedForeignLookup nameEq keyEq (actionOwner own) s t other otherTag checked distinct)

||| B′: for any native trace with an exact iterator realization, literal
||| Def. 19 on all Γ implies the checked square and reached yield laws.
||| No arbitrary-origin native replay or ambient silence is required.
export
0 exactDef19GuardLegal :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {stage : name -> Type} ->
  {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {0 initial, final : SystemState name key value world error} -> {0 source : Transitions initial final} ->
  ExactGuardRealization nameEq keyEq source stage effect ->
  ExactIteratorPairwise name gamma stage effect -> GuardLegalIndependent nameEq keyEq source
exactDef19GuardLegal {name} {key} {world} {error} {value} {gamma} {nameEq} {keyEq} {source} {stage} {effect}
    realization pairwise = MkGuardLegalIndependent square stable
  where
    0 square :
      {0 cut, afterL, afterR, endLR, endRL : SystemState name key value world error} ->
      {0 left, right : Action name key value world error} -> {0 lTag, rTag : RuleTag} ->
      GuardLegalCut nameEq keyEq source cut -> Not (actionOwner left = actionOwner right) ->
      GuardLegalMove nameEq keyEq source left lTag cut afterL ->
      GuardLegalMove nameEq keyEq source right rTag afterL endLR ->
      GuardLegalMove nameEq keyEq source right rTag cut afterR ->
      GuardLegalMove nameEq keyEq source left lTag afterR endRL ->
      EffectStateRelated keyEq (projectEffectState @{nameEq} endLR) (projectEffectState @{nameEq} endRL)
    square {cut} {afterL} {afterR} {endLR} {endRL} {left} {right} {lTag} {rTag}
        reached distinct goL thenR goR thenL =
      let 0 cutL = GuardReached reached goL
          0 cutR = GuardReached reached goR
          0 readLR = readCut realization (GuardReached cutL thenR)
          0 readRL = readCut realization (GuardReached cutR thenL)
          0 exact = exactSquareReadback (runExactIteratorWord (effect (actionOwner left)) (moveWord realization left lTag (lookupFiber @{nameEq} (actionOwner left) (registry cut))))
            (runExactIteratorWord (effect (actionOwner right)) (moveWord realization right rTag (lookupFiber @{nameEq} (actionOwner right) (registry cut))))
            (encodeCut realization cut) (encodeCut realization afterL) (encodeCut realization afterR)
            (encodeCut realization endLR) (encodeCut realization endRL)
            (exactWordCommute pairwise (actionOwner left) (actionOwner right) distinct (moveWord realization left lTag (lookupFiber @{nameEq} (actionOwner left) (registry cut))) (moveWord realization right rTag (lookupFiber @{nameEq} (actionOwner right) (registry cut))))
            (readMove realization reached goL) (readMove realization reached goR)
            (trans (cong (\word => runExactIteratorWord (effect (actionOwner right)) word (encodeCut realization afterL))
              (sym (sameWordAcrossForeign realization right rTag (\eq => distinct (sym eq)) goL)))
              (readMove realization cutL thenR))
            (trans (cong (\word => runExactIteratorWord (effect (actionOwner left)) word (encodeCut realization afterR))
              (sym (sameWordAcrossForeign realization left lTag distinct goR)))
              (readMove realization cutR thenL)) in
      MkEffectStateRelated
        (trans (ambientExact readLR) (trans (cong (effectAmbient . observeGamma realization) exact) (sym (ambientExact readRL))))
        (\n => trans (tablesExact readLR n)
          (trans (cong (\s => bindings (effectTables (observeGamma realization s) n)) exact) (sym (tablesExact readRL n))))

    0 stable :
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
    stable {cut} {moved} {probe} {foreign} {foreignTag} {actor} reached atProbe distinct go advance advanceMoved here movedHere =
      case readCursor realization reached (GuardReached reached go) atProbe advance advanceMoved here movedHere of
        (current ** (origYield, movedYield)) =>
          let 0 atOrigins = exactInverseReadback (effect actor current) (runExactIteratorWord (effect (actionOwner foreign))
                 (moveWord realization foreign foreignTag (lookupFiber @{nameEq} (actionOwner foreign) (registry cut))))
                 (encodeCut realization cut) (encodeCut realization moved) (encodeCut realization probe)
                 (snd (effect actor current (encodeCut realization cut)) (encodeCut realization probe))
                 (snd (effect actor current (encodeCut realization moved)) (encodeCut realization probe))
                 (exactStageStable pairwise actor (actionOwner foreign) distinct current
                   (moveWord realization foreign foreignTag (lookupFiber @{nameEq} (actionOwner foreign) (registry cut))))
                 (readMove realization reached go) Refl Refl in
          samePaperUndo (cong (observeGamma realization) (sym atOrigins)) movedYield origYield
