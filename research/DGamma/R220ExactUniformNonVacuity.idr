module DGamma.R220ExactUniformNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionBoundaryRetained
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5ExactGuardLegal
import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.CP5ExactLegalCuts
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactUndoReadback
import DGamma.CP5ExactUniformNative
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ReadCheckedAdvance
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R65ActiveRow
import DGamma.Effects
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220Def19ExactNonVacuity
import DGamma.R220ExactConfluenceNonVacuity
import DGamma.R220ExactGuardCuts
import DGamma.R220ExactGuardMonoids
import DGamma.R220ExactGuardNonVacuity
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

0 singleAdvanceTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {before, after : SystemState name key value world error} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} -> {tag : RuleTag} ->
  L3R48AdvanceRead ne ke actor before after component parent bit table undo view [step] tag ->
  cursorSafeLabel (the (Action name key value world error) (LAdvance actor)) tag = True -> tag = LFinishTag
singleAdvanceTag {name} {key} {world} {error} {value} {actor} (MkL3R48AdvanceRead (Left (Left raised, _))) safe =
  void (uninhabited (trans (sym (cong (cursorSafeLabel (the (Action name key value world error) (LAdvance actor))) raised)) safe))
singleAdvanceTag {name} {key} {world} {error} {value} {actor} (MkL3R48AdvanceRead (Left (Right diverted, _))) safe =
  void (uninhabited (trans (sym (cong (cursorSafeLabel (the (Action name key value world error) (LAdvance actor))) diverted)) safe))
singleAdvanceTag (MkL3R48AdvanceRead (Right (Left (Refl, _, _)))) _ impossible
singleAdvanceTag (MkL3R48AdvanceRead (Right (Right (_ ** _ ** _ ** (_, Left (_, finish, _)))))) _ = finish
singleAdvanceTag (MkL3R48AdvanceRead (Right (Right (_ ** _ ** _ ** (Refl, Right (_ ** _ ** (Refl, _, _))))))) _ impossible

0 fixtureSafeFinishTag : {0 actor : Nat} -> {0 before, after : PairState} -> {0 tag : RuleTag} ->
  RegistrarCursor actor before -> cursorSafeLabel (the PairAction (LAdvance actor)) tag = True ->
  checkedApplyAction @{pairNames} @{pairKeys} (LAdvance actor) before = Just (tag, after) -> tag = LFinishTag
fixtureSafeFinishTag {actor} {before} {after} {tag} (OnRegistrarStep {parent} {retired} {table} {acc} found) safe checked =
  singleAdvanceTag (l3r48ReadCheckedAdvance pairNames pairKeys actor before after tag r174ProvisionParent parent retired table acc
      EmptyView [r174ProvisionParentStep] found checked) safe
0 fixtureCheckedTag : {0 end : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet original) -> ExactPairTape original -> {0 before, after : PairState} ->
  {0 action : PairAction} -> {0 tag, originalTag : RuleTag} -> GuardLegalCut pairNames pairKeys original before ->
  PairGuardLabel action originalTag -> cursorSafeLabel action tag = True ->
  checkedApplyAction @{pairNames} @{pairKeys} action before = Just (tag, after) -> tag = originalTag
fixtureCheckedTag _ _ {before = MkSystemState ambient cells} {after} {tag} _ (PGInsert {n} {parent} {component}) _ checked =
  case foreignInsertPlanView pairNames pairKeys n parent component ambient cells tag after
      (checkedActionProjects pairNames pairKeys (OInsert n parent component) (MkSystemState ambient cells) after tag checked) of
    MkForeignInsertPlanView _ _ => Refl
fixtureCheckedTag _ _ {before = MkSystemState ambient cells} {after} {tag} _ (PGRetire {n}) _ checked =
  case retireSuccessView pairNames pairKeys n ambient cells tag after
      (checkedActionProjects pairNames pairKeys (ORetire n) (MkSystemState ambient cells) after tag checked) of
    MkRetireSuccessView _ _ => Refl
fixtureCheckedTag _ _ {before = MkSystemState ambient cells} {after} {tag} _ (PGRemove {n}) _ checked =
  case removeSuccessView pairNames pairKeys n ambient cells tag after
      (checkedActionProjects pairNames pairKeys (ORemove n) (MkSystemState ambient cells) after tag checked) of
    MkRemoveSuccessView _ _ _ _ => Refl
fixtureCheckedTag _ _ {before} {after} {tag} _ (PGBegin {n}) _ checked =
  rawBeginTag pairNames pairKeys n before after tag (checkedActionProjects pairNames pairKeys (LBegin n) before after tag checked)
fixtureCheckedTag alphabet model {before} {after} reached (PGFinish {n} role) safe checked =
  fixtureSafeFinishTag (pairCheckedAdvanceCursor model n role before after reached (pairLegalCursors alphabet reached) checked) safe checked

0 fixtureScopeMove : {0 end : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet original) -> ExactPairTape original ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original ->
  {0 before, after : PairState} -> {0 action : PairAction} -> {0 tag : RuleTag} -> GuardLegalCut pairNames pairKeys original before ->
  LocatedActionOccurrence action original -> cursorSafeLabel action tag = True ->
  (0 checked : checkedApplyAction @{pairNames} @{pairKeys} action before = Just (tag, after)) ->
  GuardLegalMove pairNames pairKeys original action tag before after
fixtureScopeMove alphabet model aligned prior at safe checked = case snd (locatedPhysicalMove aligned at) of
  original@(CheckedGuardMove occurs _) => case fixtureCheckedTag alphabet model prior (pairCheckedLabel alphabet original) safe checked of
    Refl => CheckedGuardMove occurs checked

0 fixtureScope : {0 end, cut : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet original -> ExactPairTape original -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original ->
  ExactLegalCut pairNames pairKeys original cut -> GuardLegalCut pairNames pairKeys original cut
fixtureScope alphabet model aligned ExactLegalOrigin = GuardOrigin
fixtureScope alphabet model aligned (ExactLegalStep prior at safe checked) =
  GuardReached (fixtureScope alphabet model aligned prior)
    (fixtureScopeMove alphabet model aligned (fixtureScope alphabet model aligned prior) at safe checked)

fixtureDecode : Nat -> (p : CoeffectSpec ToyKey) -> PairGamma -> LocalState ToyKey ToyValue ToyRuntime p
fixtureDecode actor p g = MkLocalState (effectAmbient (observePairGamma g))
  (restrictOwnedPreservingOrder @{pairKeys} p (effectTables (observePairGamma g) actor))

0 slotEditRead : {row : Type} -> {shape : List Type} ->
  (slot : Slot row shape) -> (stored : row) -> (rows : Rows shape) -> getRow slot (editRow slot (const stored) rows) = stored
slotEditRead AtHead stored (AddRow _ _) = Refl
slotEditRead (AtTail slot) stored (AddRow _ tail) = slotEditRead slot stored tail

0 fixtureRoleLookup : (role : PairRole) -> roleOf (roleName role) = Just role
fixtureRoleLookup Registrar0 = Refl
fixtureRoleLookup Registrar4 = Refl
fixtureRoleLookup Provider1 = Refl
fixtureRoleLookup Provider2 = Refl
fixtureRoleLookup Provider5 = Refl
fixtureRoleLookup Provider6 = Refl

0 fixtureRoleDecode : (role : PairRole) -> (ambient : ToyRuntime) -> (rows : Rows PairShape) -> (frame : PairFrame) ->
  fixtureDecode (roleName role) (componentProvisions (roleComponent role)) (FullState ambient rows frame) =
  normalizeLocal @{pairKeys} (componentProvisions (roleComponent role)) (MkLocalState ambient (getRow (roleSlot role) rows))
fixtureRoleDecode role ambient rows frame = rewrite fixtureRoleLookup role in Refl

0 fixtureProbe : {0 end, cut : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  ExactPairTape original -> GuardLegalCut pairNames pairKeys original cut -> (actor : Nat) -> (row : L3R65ActiveRow pairNames cut actor) ->
  (input : LocalState ToyKey ToyValue ToyRuntime (componentProvisions (activeComponent row))) ->
  (g : PairGamma ** normalizeLocal @{pairKeys} (componentProvisions (activeComponent row))
    (fixtureDecode actor (componentProvisions (activeComponent row)) g) = normalizeLocal @{pairKeys} (componentProvisions (activeComponent row)) input)
fixtureProbe modeled reached actor (MkL3R65ActiveRow component parent bit table undo view found) input =
  fromRole (pairCurrentRole modeled reached actor (MkFiber component parent bit table (Active undo view)) found) input
  where
    0 fromRole : {0 who : Nat} -> {0 c : PairComponent} -> HasRole (who, c) ->
      (local : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)) ->
      (g : PairGamma ** normalizeLocal @{pairKeys} (componentProvisions c) (fixtureDecode who (componentProvisions c) g) =
        normalizeLocal @{pairKeys} (componentProvisions c) local)
    fromRole (BornRole role _) (MkLocalState ambient stored) =
      let rows = owned (fromWorld ambient)
          frame = untouched (fromWorld ambient) in
      (FullState ambient (editRow (roleSlot role) (const stored) rows) frame **
        trans (cong (normalizeLocal @{pairKeys} (componentProvisions (roleComponent role))) (fixtureRoleDecode role ambient (editRow (roleSlot role) (const stored) rows) frame))
          (trans (normalizeLocalIdempotent @{pairKeys} (componentProvisions (roleComponent role)) (MkLocalState ambient (getRow (roleSlot role) (editRow (roleSlot role) (const stored) rows))))
            (cong (normalizeLocal @{pairKeys} (componentProvisions (roleComponent role)) . MkLocalState ambient) (slotEditRead (roleSlot role) stored rows))))

0 FixtureMeaning : (actor : Nat) -> ExactCursorCode ToyKey ToyValue ToyRuntime String -> PairStage actor -> Type
FixtureMeaning actor code stage =
  (code = MkExactCursorCode r174ProvisionParent [r174ProvisionParentStep],
   (g : PairGamma) -> fst (pairStageEffect actor stage g) = g,
   (origin, probe : PairGamma) -> snd (pairStageEffect actor stage origin) probe = probe)

0 fixtureInverseIdle : {0 actor : Nat} -> (role : RegistrarAt actor) -> (s, x : PairGamma) ->
  snd (pairStageEffect actor (registrarStageCode role) s) x = x
fixtureInverseIdle RealRegistrar0 s x = singletonIdleInverse providerTick (roleSlot Registrar0) (Just 0) s x
fixtureInverseIdle RealRegistrar4 s x = singletonIdleInverse providerTick (roleSlot Registrar4) (Just 0) s x

0 fixtureMeaning : (actor : Nat) -> (code : ExactCursorCode ToyKey ToyValue ToyRuntime String) -> (l, r : PairStage actor) ->
  FixtureMeaning actor code l -> FixtureMeaning actor code r ->
  ((g : PairGamma) -> fst (pairStageEffect actor l g) = fst (pairStageEffect actor r g),
   (origin, probe : PairGamma) -> snd (pairStageEffect actor l origin) probe = snd (pairStageEffect actor r origin) probe)
fixtureMeaning actor _ _ _ (_, fl, il) (_, fr, ir) =
  (\g => trans (fl g) (sym (fr g)), \g, p => trans (il g p) (sym (ir g p)))

0 fixtureCaptureIsIdentity : {0 before : PairState} -> {0 table : OwnedTable ToyKey ToyValue DGamma.CalculusChecks.toyEmptySpec} ->
  (native : L3R48StageYield pairNames pairKeys before r174ProvisionParent table EmptyView r174ProvisionParentStep) ->
  stageInverse native = id
fixtureCaptureIsIdentity (MkL3R48StageYield NoDepValues _ _ _ Refl) = Refl

0 fixtureNativeSafe : {0 actor : Nat} -> {0 before, after : PairState} -> {0 edge : Transition before after} ->
  {0 c : PairComponent} -> {0 view : View Nat (dependencies (componentDependencies c))} ->
  {0 head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  {0 prior : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)} ->
  (native : L3R48NativeYield pairNames pairKeys actor edge c view head tail prior) ->
  cursorSafeLabel (the PairAction (LAdvance actor)) (nativeTag native) = True
fixtureNativeSafe native = case nativeDestination native of
  Left (_, finish, _) => rewrite finish in Refl
  Right (_ ** _ ** (_, iter, _)) => rewrite iter in Refl

0 fixtureShapeCode : (c : PairComponent) -> (view : View Nat (dependencies (componentDependencies c))) ->
  {0 head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  RegistrarStageShape c view head tail -> MkExactCursorCode c (head :: tail) = MkExactCursorCode r174ProvisionParent [r174ProvisionParentStep]
fixtureShapeCode _ (ProviderView _ _) RealRegistrarStage impossible
fixtureShapeCode _ EmptyView RealRegistrarStage = Refl

0 fixtureShapeInverse : {0 before : PairState} -> (c : PairComponent) -> {0 table : OwnedTable ToyKey ToyValue (componentProvisions c)} ->
  (view : View Nat (dependencies (componentDependencies c))) ->
  {0 head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  RegistrarStageShape c view head tail -> (native : L3R48StageYield pairNames pairKeys before c table view head) -> stageInverse native = id
fixtureShapeInverse _ (ProviderView _ _) RealRegistrarStage _ impossible
fixtureShapeInverse _ EmptyView RealRegistrarStage native = fixtureCaptureIsIdentity native

0 fixtureShapeReading : {0 end : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  {0 actor : Nat} -> {0 before, after : PairState} -> {0 c : PairComponent} ->
  {0 head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  {0 undo : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)} ->
  (cursor : ExactLegalAdvance pairNames pairKeys original actor before after c head tail undo) -> (role : RegistrarAt actor) ->
  RegistrarStageShape c (cursorView cursor) head tail -> worldState before = worldState after ->
  ExactAdvanceReading {effect = pairStageEffect} encodePairCut observePairGamma fixtureDecode FixtureMeaning actor cursor
fixtureShapeReading {actor} {before} {after} {c} cursor role shape world =
  MkExactAdvanceReading (registrarStageCode role) (fixtureShapeCode c (cursorView cursor) shape, fixtureForwardIdle role, fixtureInverseIdle role)
    (trans (fixtureForwardIdle role (encodePairCut before)) (cong fromWorld world))
    (trans (fixtureInverseIdle role (encodePairCut before) (encodePairCut after)) (cong fromWorld (sym world)))
    (\g => trans (cong (\u => normalizeLocal @{pairKeys} (componentProvisions c)
      (u (normalizeLocal @{pairKeys} (componentProvisions c) (fixtureDecode actor (componentProvisions c) g))))
      (trans (sym (cursorInverse cursor)) (fixtureShapeInverse c (cursorView cursor) shape (nativeEvaluation (cursorNative cursor)))))
      (trans (normalizeLocalIdempotent @{pairKeys} (componentProvisions c) (fixtureDecode actor (componentProvisions c) g))
        (cong (normalizeLocal @{pairKeys} (componentProvisions c) . fixtureDecode actor (componentProvisions c))
          (sym (fixtureInverseIdle role (encodePairCut before) g)))))
    (\owner, _, g => cong (\s => bindings (effectTables (observePairGamma s) owner)) (fixtureForwardIdle role g))

0 fixtureUniformAdvance : {0 end : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet original -> ExactPairTape original -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original ->
  (actor : Nat) -> {0 before, after : PairState} -> {0 c : PairComponent} ->
  {0 head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  {0 undo : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)} ->
  (cursor : ExactLegalAdvance pairNames pairKeys original actor before after c head tail undo) ->
  ExactAdvanceReading {effect = pairStageEffect} encodePairCut observePairGamma fixtureDecode FixtureMeaning actor cursor
fixtureUniformAdvance {original} alphabet modeled aligned actor {before} {after} cursor =
  fixtureShapeReading cursor role
    (pairLiveRegistrarShape (pairCheckedAdvanceCursor modeled actor role before after reached (pairLegalCursors alphabet reached)
      (nativeChecked (cursorNative cursor))) (GuardCursorAt (nativeSource (cursorNative cursor))))
    (pairMoveWorld alphabet modeled reached (fixtureScopeMove alphabet modeled aligned reached (cursorAction cursor)
      (fixtureNativeSafe (cursorNative cursor)) (nativeChecked (cursorNative cursor))))
  where
    0 advanceRole : {0 tag : RuleTag} -> PairGuardLabel (LAdvance actor) tag -> RegistrarAt actor
    advanceRole (PGFinish role) = role

    0 role : RegistrarAt actor
    role = advanceRole (pairCheckedLabel alphabet (snd (locatedPhysicalMove aligned (cursorAction cursor))))

    0 reached : GuardLegalCut pairNames pairKeys original before
    reached = fixtureScope alphabet modeled aligned (cursorReached cursor)

0 fixtureEncodeFrame : {0 before, after : PairState} ->
  EffectStateRelated pairKeys (projectEffectState @{pairNames} before) (projectEffectState @{pairNames} after) ->
  encodePairCut before = encodePairCut after
fixtureEncodeFrame {before = MkSystemState _ _} {after = MkSystemState _ _} frame = cong fromWorld (ambientExact frame)

||| The complete R214/R220 map family, including the dormant non-id
||| providers, realizes every checked closing-free cut of its original
||| alphabet. Neither the seed nor a word returned by search occurs here.
export
0 fixtureUniformNative : {0 end : PairState} -> {0 original : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet original -> ExactPairTape original -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original ->
  ExactUniformNative pairNames pairKeys original PairStage pairStageEffect
fixtureUniformNative alphabet modeled aligned = MkExactUniformNative encodePairCut observePairGamma fixtureDecode FixtureMeaning
  pairExactIteratorLaws fixtureEncodeFrame
  (\reached => readFixtureCut alphabet modeled (fixtureScope alphabet modeled aligned reached))
  (fixtureUniformAdvance alphabet modeled aligned) fixtureMeaning
  (\reached => fixtureProbe modeled (fixtureScope alphabet modeled aligned reached))

||| The original's physical forward labels use the same literal stage
||| interpretation as the closing-free routes in the uniform model.
export
0 fixtureUniformSourceCode : {0 end : PairState} -> {original : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet original) -> (model : ExactPairTape original) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original) ->
  (letter : L3R61Forward original) -> representsCursor (fixtureUniformNative alphabet model aligned) (forwardActor letter)
    (exactCursorCode letter) (stageAtPhysical (fixturePhysicalRealization alphabet model aligned) letter)
fixtureUniformSourceCode alphabet model aligned letter =
  (fixtureShapeCode (forwardComponent letter) (forwardView letter) (fixtureLabelShape alphabet model aligned letter),
   fixtureForwardIdle (fixturePhysicalRole alphabet aligned letter), fixtureInverseIdle (fixturePhysicalRole alphabet aligned letter))

export
0 fixtureUniformSourceEncoding : {0 end : PairState} -> {original : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet original) -> (model : ExactPairTape original) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original) -> (s : PairState) ->
  encodePhysical (fixturePhysicalRealization alphabet model aligned) s = encodeNative (fixtureUniformNative alphabet model aligned) s
fixtureUniformSourceEncoding _ _ _ _ = Refl

export
0 fixtureUniformSourceDecode : {0 end : PairState} -> {original : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet original) -> (model : ExactPairTape original) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original) ->
  (actor : Nat) -> (p : CoeffectSpec ToyKey) -> (g : PairGamma) ->
  normalizeLocal @{pairKeys} p (decodeUndoLocal (fixtureUndoReadback alphabet model aligned) actor p g) =
  normalizeLocal @{pairKeys} p (decodeNative (fixtureUniformNative alphabet model aligned) actor p g)
fixtureUniformSourceDecode alphabet model aligned actor p g = cong (normalizeLocal @{pairKeys} p)
  (fixtureUndoDecoder alphabet model aligned actor p g)

0 fixtureShapeTotal : (c : PairComponent) -> (view : View Nat (dependencies (componentDependencies c))) ->
  {0 head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))} ->
  RegistrarStageShape c view head tail -> (capability : DepValues ToyKey ToyValue (dependencies (componentDependencies c))) ->
  (input : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)) ->
  (output : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) **
    undo : (LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)) **
    runStepEffect head capability input = Right (output, undo))
fixtureShapeTotal _ (ProviderView _ _) RealRegistrarStage _ _ impossible
fixtureShapeTotal _ EmptyView RealRegistrarStage NoDepValues (MkLocalState ambient table) = (MkLocalState ambient table ** id ** Refl)

||| Totality is of the actual pure callback at every capability and
||| input. It does not assert that Advance is enabled at any other cut.
export
0 fixtureOriginalHeadTotal : {0 end : PairState} -> {original : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet original) -> (model : ExactPairTape original) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys original) ->
  (letter : L3R61Forward original) -> (capability : DepValues ToyKey ToyValue (dependencies (componentDependencies (forwardComponent letter)))) ->
  (input : LocalState ToyKey ToyValue ToyRuntime (componentProvisions (forwardComponent letter))) ->
  (output : LocalState ToyKey ToyValue ToyRuntime (componentProvisions (forwardComponent letter)) **
    undo : (LocalState ToyKey ToyValue ToyRuntime (componentProvisions (forwardComponent letter)) ->
      LocalState ToyKey ToyValue ToyRuntime (componentProvisions (forwardComponent letter))) **
    runStepEffect (forwardStep letter) capability input = Right (output, undo))
fixtureOriginalHeadTotal alphabet model aligned letter = fixtureShapeTotal (forwardComponent letter) (forwardView letter)
  (fixtureLabelShape alphabet model aligned letter)
