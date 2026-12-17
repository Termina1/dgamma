module DGamma.R220ExactGuardCuts

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionIndependence
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220Def19ExactNonVacuity
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

public export
PairComponent : Type
PairComponent = Component ToyKey ToyValue ToyRuntime String

public export
PairFiber : Type
PairFiber = Fiber Nat ToyKey ToyValue ToyRuntime String

public export
PairEffects : Type
PairEffects = EffectState Nat ToyKey ToyValue ToyRuntime

public export
data RegistrarAt : Nat -> Type where
  RealRegistrar0 : RegistrarAt 0
  RealRegistrar4 : RegistrarAt 4

public export
data PairGuardLabel : PairAction -> RuleTag -> Type where
  PGInsert : {0 n : Nat} -> {0 parent : Parent Nat} -> {0 component : PairComponent} ->
    PairGuardLabel (OInsert n parent component) OInsertTag
  PGRetire : {0 n : Nat} -> PairGuardLabel (ORetire n) ORetireTag
  PGRemove : {0 n : Nat} -> PairGuardLabel (ORemove n) ORemoveTag
  PGBegin : {0 n : Nat} -> PairGuardLabel (LBegin n) LBeginTag
  PGFinish : {0 n : Nat} -> RegistrarAt n -> PairGuardLabel (LAdvance n) LFinishTag

public export
data PairGuardAlphabet : {0 first, end : PairState} -> Transitions first end -> Type where
  PGEnd : {0 end : PairState} -> PairGuardAlphabet (NoTransitions {state = end})
  PGMore : {0 first, mid, end : PairState} ->
    {0 head : Transition first mid} -> {0 tail : Transitions mid end} ->
    PairGuardLabel (transitionAction head) (transitionTag head) -> PairGuardAlphabet tail ->
    PairGuardAlphabet (MoreTransitions head tail)

public export
0 pairABAlphabet : PairGuardAlphabet pairAB
pairABAlphabet = PGMore PGInsert $ PGMore PGInsert $
  PGMore PGBegin $ PGMore PGInsert $ PGMore PGRetire $ PGMore (PGFinish RealRegistrar4) $ PGMore PGRemove $
  PGMore PGInsert $ PGMore PGRetire $ PGMore PGRemove $
  PGMore PGBegin $ PGMore PGInsert $ PGMore PGRetire $ PGMore (PGFinish RealRegistrar0) $ PGMore PGRemove $
  PGMore PGInsert $ PGMore PGRetire $ PGMore PGRemove PGEnd

public export
0 pairBAAlphabet : PairGuardAlphabet pairBA
pairBAAlphabet = PGMore PGInsert $ PGMore PGInsert $
  PGMore PGBegin $ PGMore PGInsert $ PGMore PGRetire $ PGMore (PGFinish RealRegistrar0) $ PGMore PGRemove $
  PGMore PGInsert $ PGMore PGRetire $ PGMore PGRemove $
  PGMore PGBegin $ PGMore PGInsert $ PGMore PGRetire $ PGMore (PGFinish RealRegistrar4) $ PGMore PGRemove $
  PGMore PGInsert $ PGMore PGRetire $ PGMore PGRemove PGEnd

0 labelAt : {0 first, end, before, after : PairState} -> {0 source : Transitions first end} ->
  {0 edge : Transition before after} -> PairGuardAlphabet source -> OccursIn edge source ->
  PairGuardLabel (transitionAction edge) (transitionTag edge)
labelAt (PGMore label _) OccursHere = label
labelAt (PGMore _ tail) (OccursLater later) = labelAt tail later

public export
0 pairCheckedLabel : {0 end, before, after : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  {0 action : PairAction} -> {0 tag : RuleTag} -> PairGuardAlphabet source ->
  GuardLegalMove pairNames pairKeys source action tag before after -> PairGuardLabel action tag
pairCheckedLabel alphabet (CheckedGuardMove occurs _) = labelAt alphabet occurs

0 cursorSafe : {0 action : PairAction} -> {0 tag : RuleTag} -> PairGuardLabel action tag -> cursorSafeLabel action tag = True
cursorSafe PGInsert = Refl
cursorSafe PGRetire = Refl
cursorSafe PGRemove = Refl
cursorSafe PGBegin = Refl
cursorSafe (PGFinish _) = Refl

public export
0 pairLegalCursors : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> GuardLegalCut pairNames pairKeys source cut -> LiteralCursors pairNames cut
pairLegalCursors alphabet GuardOrigin = literalCursorsEmpty pairNames (r213PairCut 0) Refl
pairLegalCursors alphabet (GuardReached {action} {tag} {before} {after} reached moved@(CheckedGuardMove _ checked)) =
  literalCursorsStep pairNames pairKeys action tag before after checked (cursorSafe (pairCheckedLabel alphabet moved))
    (pairLegalCursors alphabet reached)
0 noFixtureOwner : (actor : Nat) -> (fiber : PairFiber) ->
  lookupFiber @{pairNames} actor (registry (r213PairCut 0)) = Just fiber -> Void
noFixtureOwner actor fiber Refl impossible

0 reachedBirth : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  GuardLegalCut pairNames pairKeys source cut ->
  (actor : Nat) -> (fiber : PairFiber) -> lookupFiber @{pairNames} actor (registry cut) = Just fiber ->
  (parent : Parent Nat ** LocatedActionOccurrence (OInsert actor parent (fiberComponent fiber)) source)
reachedBirth GuardOrigin actor fiber found = void (noFixtureOwner actor fiber found)
reachedBirth {source} (GuardReached {action} {tag} {before} {after} reached
    (CheckedGuardMove {original} occurs checked)) actor fiber found =
  rawComponentBirthStep Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys source action before after tag
    (checkedActionProjects pairNames pairKeys action before after tag checked)
    (occursInGivesLocatedAction (Fired pairNames pairKeys action tag original) source occurs)
    (reachedBirth reached) actor fiber found

0 birthMemberUnder : {0 first, mid, end : PairState} ->
  (step : Transition first mid) -> (rest : Transitions mid end) ->
  {0 entry : (Nat, PairComponent)} -> Elem entry (births rest) -> Elem entry (births (MoreTransitions step rest))
birthMemberUnder (Fired _ _ (OInsert _ _ _) _ _) rest later = There later
birthMemberUnder (Fired _ _ (ORetire _) _ _) rest later = later
birthMemberUnder (Fired _ _ (ORemove _) _ _) rest later = later
birthMemberUnder (Fired _ _ (LBegin _) _ _) rest later = later
birthMemberUnder (Fired _ _ (LAdvance _) _ _) rest later = later
birthMemberUnder (Fired _ _ (LDivert _) _ _) rest later = later
birthMemberUnder (Fired _ _ (LLeave _) _ _) rest later = later
birthMemberUnder (Fired _ _ (LUnload _) _ _) rest later = later

0 birthInSplit : {0 first, before, after, end : PairState} ->
  (pre : Transitions first before) -> (edge : Transition before after) -> (post : Transitions after end) ->
  (actor : Nat) -> (parent : Parent Nat) -> (component : PairComponent) ->
  transitionAction edge = OInsert actor parent component ->
  Elem (actor, component) (births (appendTransitions pre (MoreTransitions edge post)))
birthInSplit NoTransitions (Fired _ _ (OInsert actor parent component) _ _) post actor parent component Refl = Here
birthInSplit NoTransitions (Fired _ _ (ORetire _) _ _) _ _ _ _ Refl impossible
birthInSplit NoTransitions (Fired _ _ (ORemove _) _ _) _ _ _ _ Refl impossible
birthInSplit NoTransitions (Fired _ _ (LBegin _) _ _) _ _ _ _ Refl impossible
birthInSplit NoTransitions (Fired _ _ (LAdvance _) _ _) _ _ _ _ Refl impossible
birthInSplit NoTransitions (Fired _ _ (LDivert _) _ _) _ _ _ _ Refl impossible
birthInSplit NoTransitions (Fired _ _ (LLeave _) _ _) _ _ _ _ Refl impossible
birthInSplit NoTransitions (Fired _ _ (LUnload _) _ _) _ _ _ _ Refl impossible
birthInSplit (MoreTransitions head rest) edge post actor parent component label =
  birthMemberUnder head (appendTransitions rest (MoreTransitions edge post)) (birthInSplit rest edge post actor parent component label)

0 birthRole : {0 word : List (Nat, PairComponent)} -> {0 entry : (Nat, PairComponent)} ->
  All HasRole word -> Elem entry word -> HasRole entry
birthRole (role :: _) Here = role
birthRole (_ :: others) (There later) = birthRole others later

public export
0 pairCurrentRole : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  ExactPairTape source -> GuardLegalCut pairNames pairKeys source cut ->
  (actor : Nat) -> (fiber : PairFiber) -> lookupFiber @{pairNames} actor (registry cut) = Just fiber ->
  HasRole (actor, fiberComponent fiber)
pairCurrentRole {source} modeled reached actor fiber found = case reachedBirth reached actor fiber found of
  (parent ** MkLocatedActionOccurrence _ _ pre edge post label split) =>
    birthRole (actualBirths modeled) (replace {p = \t => Elem (actor, fiberComponent fiber) (births t)}
      split (birthInSplit pre edge post actor parent (fiberComponent fiber) label))

0 registrarComponent : {0 actor : Nat} -> {0 c : PairComponent} -> RegistrarAt actor -> HasRole (actor, c) -> c = r174ProvisionParent
registrarComponent RealRegistrar0 (BornRole Registrar0 _) = Refl
registrarComponent RealRegistrar4 (BornRole Registrar4 _) = Refl

0 literalSingleton : {0 a : Type} -> {0 stage : a} -> (rest : List a) -> LiteralProgramSuffix [stage] rest -> rest = [stage]
literalSingleton [] (MkLiteralProgramSuffix _ neverEmpty) = case neverEmpty Refl of Refl impossible
literalSingleton [stage] (MkLiteralProgramSuffix SuffixHere _) = Refl
literalSingleton (_ :: _) (MkLiteralProgramSuffix (SuffixLater later) _) = case later of
  SuffixHere impossible
  SuffixLater _ impossible

public export
data RegistrarCursor : Nat -> PairState -> Type where
  OnRegistrarStep : {0 actor : Nat} -> {0 cut : PairState} ->
    {0 parent : Parent Nat} -> {0 retired : Bool} ->
    {0 table : OwnedTable ToyKey ToyValue DGamma.CalculusChecks.toyEmptySpec} ->
    {0 acc : LocalState ToyKey ToyValue ToyRuntime DGamma.CalculusChecks.toyEmptySpec ->
      LocalState ToyKey ToyValue ToyRuntime DGamma.CalculusChecks.toyEmptySpec} ->
    (0 found : lookupFiber @{pairNames} actor (registry cut) = Just
      (MkFiber r174ProvisionParent parent retired table (Reloading [r174ProvisionParentStep] acc EmptyView))) ->
    RegistrarCursor actor cut

0 readRegistrarRow : (actor : Nat) -> (c : PairComponent) -> c = r174ProvisionParent ->
  (ambient : ToyRuntime) -> (cells : Registry Nat ToyKey ToyValue ToyRuntime String) ->
  (parent : Parent Nat) -> (retired : Bool) -> (table : OwnedTable ToyKey ToyValue (componentProvisions c)) ->
  (life : Lifecycle ToyKey ToyValue ToyRuntime String Nat (dependencies (componentDependencies c)) (componentProvisions c)) ->
  {0 tag : RuleTag} -> (after : PairState) ->
  lookupFiber @{pairNames} actor cells = Just (MkFiber c parent retired table life) ->
  LiteralCursor (MkFiber c parent retired table life) ->
  applyAction @{pairNames} @{pairKeys} (LAdvance actor) (MkSystemState ambient cells) = Just (tag, after) ->
  RegistrarCursor actor (MkSystemState ambient cells)
readRegistrarRow actor _ Refl ambient cells parent retired table (Inactive _) after found cursor raw =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl)) raw))
readRegistrarRow actor _ Refl ambient cells parent retired table (Active _ EmptyView) after found cursor raw =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl)) raw))
readRegistrarRow actor _ Refl ambient cells parent retired table (Unloading _ EmptyView _) after found cursor raw =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl)) raw))
readRegistrarRow actor _ Refl ambient cells parent retired table (Reloading rest acc EmptyView) after found cursor raw =
  OnRegistrarStep (replace {p = \xs => lookupFiber @{pairNames} actor cells = Just
    (MkFiber r174ProvisionParent parent retired table (Reloading xs acc EmptyView))} (literalSingleton rest cursor) found)

0 readRegistrarLookup : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  ExactPairTape source -> (actor : Nat) -> RegistrarAt actor ->
  (ambient : ToyRuntime) -> (cells : Registry Nat ToyKey ToyValue ToyRuntime String) -> {0 tag : RuleTag} -> (after : PairState) ->
  GuardLegalCut pairNames pairKeys source (MkSystemState ambient cells) -> LiteralCursors pairNames (the PairState (MkSystemState ambient cells)) ->
  (observed : Maybe PairFiber) -> lookupFiber @{pairNames} actor cells = observed ->
  applyAction @{pairNames} @{pairKeys} (LAdvance actor) (MkSystemState ambient cells) = Just (tag, after) ->
  RegistrarCursor actor (MkSystemState ambient cells)
readRegistrarLookup modeled actor registrar ambient cells after reached cursors Nothing found raw =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl)) raw))
readRegistrarLookup modeled actor registrar ambient cells after reached cursors
    (Just row@(MkFiber component parent retired table life)) found raw =
  readRegistrarRow actor component (registrarComponent registrar (pairCurrentRole modeled reached actor row found))
    ambient cells parent retired table life after found (cursors actor row found) raw

export
0 pairCheckedAdvanceCursor : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  ExactPairTape source -> (actor : Nat) -> RegistrarAt actor -> (before, after : PairState) -> {0 tag : RuleTag} ->
  GuardLegalCut pairNames pairKeys source before -> LiteralCursors pairNames before ->
  checkedApplyAction @{pairNames} @{pairKeys} (LAdvance actor) before = Just (tag, after) -> RegistrarCursor actor before
pairCheckedAdvanceCursor modeled actor registrar (MkSystemState ambient cells) after {tag} reached cursors checked =
  readRegistrarLookup modeled actor registrar ambient cells after reached cursors
    (lookupFiber @{pairNames} actor cells) Refl
    (checkedActionProjects pairNames pairKeys (LAdvance actor) (MkSystemState ambient cells) after tag checked)

public export
0 pairCheckedFinishCursor : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  ExactPairTape source -> (actor : Nat) -> RegistrarAt actor -> (before, after : PairState) ->
  GuardLegalCut pairNames pairKeys source before -> LiteralCursors pairNames before ->
  checkedApplyAction @{pairNames} @{pairKeys} (LAdvance actor) before = Just (LFinishTag, after) ->
  RegistrarCursor actor before
pairCheckedFinishCursor modeled actor registrar before after reached cursors checked =
  pairCheckedAdvanceCursor modeled actor registrar before after reached cursors checked

||| The current checked registrar landing has no ambient effect and writes
||| its genuinely empty provision row. The original source locus is unused.
0 currentRegistrarEffect : (actor : Nat) -> (cut : PairState) -> RegistrarCursor actor cut ->
  (s : PairEffects) -> partialEffectMapFor pairNames pairKeys (LAdvance actor) LFinishTag cut s =
  Just (setEffectTable @{pairNames} actor emptyContext s)
currentRegistrarEffect actor cut (OnRegistrarStep found) (MkEffectState ambient tables) =
  rewrite found in rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairKeys}
    DGamma.CalculusChecks.toyEmptySpec (tables actor)) in Refl

public export
0 PairEmptyTables : PairEffects -> Type
PairEmptyTables s = (n : Nat) -> bindings (effectTables s n) = []

public export
0 clearEmptyTables : (actor : Nat) -> (s : PairEffects) -> PairEmptyTables s ->
  PairEmptyTables (setEffectTable @{pairNames} actor emptyContext s)
clearEmptyTables actor s empty n with (decEq @{pairNames} n actor)
  clearEmptyTables actor s empty actor | Yes Refl = Refl
  clearEmptyTables actor s empty n | No _ = empty n

0 observeCurrentMap : {0 action : PairAction} -> {0 tag : RuleTag} -> {0 before, after : PairState} ->
  (s : PairEffects) -> ActualEffectFrame pairNames pairKeys action tag before after ->
  partialEffectMapFor pairNames pairKeys action tag before (projectEffectState @{pairNames} before) = Just s ->
  EffectStateRelated pairKeys s (projectEffectState @{pairNames} after)
observeCurrentMap {action} {tag} {before} {after} s (MkActualEffectFrame frame) runs =
  outcome (replace {p = \actual => PartialRelated PairEffects (EffectStateRelated pairKeys)
    actual (Just (projectEffectState @{pairNames} after))} runs frame)
  where
    0 outcome : PartialRelated PairEffects (EffectStateRelated pairKeys) (Just s) (Just (projectEffectState @{pairNames} after)) ->
      EffectStateRelated pairKeys s (projectEffectState @{pairNames} after)
    outcome (PartialDefined seen) = seen

0 emptyReadOutput : {0 action : PairAction} -> {0 tag : RuleTag} -> {0 before, after : PairState} ->
  (s : PairEffects) -> effectAmbient s = worldState before -> PairEmptyTables s ->
  ActualEffectFrame pairNames pairKeys action tag before after ->
  partialEffectMapFor pairNames pairKeys action tag before (projectEffectState @{pairNames} before) = Just s ->
  (worldState before = worldState after, PairEmptyTables (projectEffectState @{pairNames} after))
emptyReadOutput s sameWorld allEmpty frame exact =
  let 0 seen = observeCurrentMap s frame exact in
  (trans (sym sameWorld) (ambientExact seen), \n => trans (sym (tablesExact seen n)) (allEmpty n))

0 clearCurrentMap : {0 action : PairAction} -> {0 tag : RuleTag} -> {0 before, after : PairState} ->
  PairEmptyTables (projectEffectState @{pairNames} before) ->
  ActualEffectFrame pairNames pairKeys action tag before after ->
  partialEffectMapFor pairNames pairKeys action tag before (projectEffectState @{pairNames} before) =
    Just (setEffectTable @{pairNames} (actionOwner action) emptyContext (projectEffectState @{pairNames} before)) ->
  (worldState before = worldState after, PairEmptyTables (projectEffectState @{pairNames} after))
clearCurrentMap {action} {before} allEmpty frame ran =
  emptyReadOutput (setEffectTable @{pairNames} (actionOwner action) emptyContext (projectEffectState @{pairNames} before))
    Refl (clearEmptyTables (actionOwner action) (projectEffectState @{pairNames} before) allEmpty) frame ran

0 readPairMove : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source -> {0 before, after : PairState} -> {0 action : PairAction} -> {0 tag : RuleTag} ->
  GuardLegalCut pairNames pairKeys source before -> PairEmptyTables (projectEffectState @{pairNames} before) ->
  PairGuardLabel action tag -> checkedApplyAction @{pairNames} @{pairKeys} action before = Just (tag, after) ->
  (worldState before = worldState after, PairEmptyTables (projectEffectState @{pairNames} after))
readPairMove {before} {after} alph model reached allEmpty PGInsert checked =
  clearCurrentMap allEmpty (actualTransitionEffectFrame pairNames pairKeys _ _ before after checked) Refl
readPairMove {before} {after} alph model reached allEmpty PGRetire checked =
  emptyReadOutput (projectEffectState @{pairNames} before) Refl allEmpty (actualTransitionEffectFrame pairNames pairKeys _ _ before after checked) Refl
readPairMove {before} {after} alph model reached allEmpty PGRemove checked =
  clearCurrentMap allEmpty (actualTransitionEffectFrame pairNames pairKeys _ _ before after checked) Refl
readPairMove {before} {after} alph model reached allEmpty PGBegin checked =
  emptyReadOutput (projectEffectState @{pairNames} before) Refl allEmpty (actualTransitionEffectFrame pairNames pairKeys _ _ before after checked) Refl
readPairMove {before} {after} alph model reached allEmpty (PGFinish {n} registrar) checked =
  clearCurrentMap allEmpty (actualTransitionEffectFrame pairNames pairKeys _ _ before after checked)
    (currentRegistrarEffect n before (pairCheckedFinishCursor model n registrar before after reached (pairLegalCursors alph reached) checked)
      (projectEffectState @{pairNames} before))

||| Invariants of the actual checked replays of the two source alphabets,
||| not global ambient silence of all six paper callback programs.
public export
0 pairLegalEmpty : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source -> GuardLegalCut pairNames pairKeys source cut ->
  PairEmptyTables (projectEffectState @{pairNames} cut)
pairLegalEmpty alph model GuardOrigin _ = Refl
pairLegalEmpty alph model (GuardReached reached move@(CheckedGuardMove _ checked)) n =
  snd (readPairMove alph model reached (pairLegalEmpty alph model reached) (pairCheckedLabel alph move) checked) n

public export
0 pairMoveWorld : {0 end, before, after : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  {0 action : PairAction} -> {0 tag : RuleTag} -> PairGuardAlphabet source -> ExactPairTape source ->
  GuardLegalCut pairNames pairKeys source before -> GuardLegalMove pairNames pairKeys source action tag before after ->
  worldState before = worldState after
pairMoveWorld alph model reached move@(CheckedGuardMove _ checked) =
  fst (readPairMove alph model reached (pairLegalEmpty alph model reached) (pairCheckedLabel alph move) checked)

public export
data RegistrarStageShape : (component : PairComponent) ->
  View Nat (dependencies (componentDependencies component)) ->
  StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies component)) (componentProvisions component) ->
  List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies component)) (componentProvisions component)) -> Type where
  RealRegistrarStage : RegistrarStageShape r174ProvisionParent EmptyView r174ProvisionParentStep []

0 sameCurrentShape :
  {0 c, other : PairComponent} -> {0 v : View Nat (dependencies (componentDependencies c))} ->
  {0 step : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 rest : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  {0 v2 : View Nat (dependencies (componentDependencies other))} ->
  {0 step2 : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies other)) (componentProvisions other)} ->
  {0 rest2 : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies other)) (componentProvisions other))} ->
  {0 p, q : Parent Nat} -> {0 b, d : Bool} ->
  {0 table : OwnedTable ToyKey ToyValue (componentProvisions c)} ->
  {0 fixed : OwnedTable ToyKey ToyValue (componentProvisions other)} ->
  {0 acc : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)} ->
  {0 base : LocalState ToyKey ToyValue ToyRuntime (componentProvisions other) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions other)} ->
  MkFiber c p b table (Reloading (step :: rest) acc v) =
    MkFiber other q d fixed (Reloading (step2 :: rest2) base v2) ->
    RegistrarStageShape other v2 step2 rest2 -> RegistrarStageShape c v step rest
sameCurrentShape Refl known = known

public export
0 pairLiveRegistrarShape : {0 cut : PairState} -> {0 actor : Nat} ->
  {0 c : PairComponent} -> {0 v : View Nat (dependencies (componentDependencies c))} ->
  {0 step : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 rest : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  RegistrarCursor actor cut -> GuardLiveCursor pairNames actor c v step rest cut -> RegistrarStageShape c v step rest
pairLiveRegistrarShape (OnRegistrarStep registrar) (GuardCursorAt live) =
  sameCurrentShape (justInjective (trans (sym live) registrar)) RealRegistrarStage
