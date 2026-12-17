module DGamma.CP5ExactProjectSeed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalSuffix
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactPrefixProjection
import DGamma.CP5ExactProjectedAdvance
import DGamma.CP5ExactProjectedOmit
import DGamma.CP5ExactProjectedProviders
import DGamma.CP5ExactProjectedRows
import DGamma.CP5ExactProjectedRules
import DGamma.CP5ExactProjectionFrameCases
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5ExactSeedProvision
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5ReachedProjectionHead
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48ReadCheckedAdvance
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Capture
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

||| One-operation realization needed when replaying retained heads. Every
||| readback has a real native guard witness and literal cursor. Beyond
||| pure callback totality, this does not assert progress at untested cuts.
public export
record ExactSeedModel {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) where
  constructor MkExactSeedModel
  0 physicalHeadTotal : (label : L3R61Forward whole) -> TotalNativeStep (forwardStep label)
  0 projectedHeadReadback : (label : L3R61Forward whole) -> {0 cut, next : SystemState name key value world error} ->
    {0 tape : Transitions first cut} -> {0 actions : List (Action name key value world error)} ->
    (0 word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
    ({action : Action name key value world error} -> LocatedActionOccurrence action tape -> LocatedActionOccurrence action whole) ->
    cursorSafeLabel {name} {key} {world} {error} {value} (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) = True ->
    GuardLegalMove ne ke whole (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) cut next ->
    GuardLiveCursor ne (forwardActor label) (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) cut ->
    letterForward effect (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model) label)
      (encodePhysical model cut) = encodePhysical model next

||| A checked safe nonempty Advance yields its actual native evaluation
||| and the inverse returned at this cut, not the original edge's inverse.
export
0 readExactSeedAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last, cut, next : SystemState name key value world error} ->
  {whole : Transitions first last} -> {actor : name} -> {tag : RuleTag} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  cursorSafeLabel {value} (LAdvance actor) tag = True ->
  GuardLegalMove ne ke whole (LAdvance actor) tag cut next -> GuardLiveCursor ne actor component view head tail cut ->
  (prior : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
    edge : Transition cut next ** L3R48NativeYield ne ke actor edge component view head tail prior)
readExactSeedAdvance {ne} {ke} {cut} {next} {actor} {tag} {component} {view} {head} {tail} safe
    (CheckedGuardMove _ checked) (GuardCursorAt {parent} {retired} {table} {undo} found) =
  case advanceRead (l3r48ReadCheckedAdvance ne ke actor cut next tag component parent retired table undo view (head :: tail) found checked) of
    Left (Left raises, _) => void (case raises of Refl => uninhabited safe)
    Left (Right diverts, _) => void (case diverts of Refl => uninhabited safe)
    Right (Left (empty, _, _)) => case empty of Refl impossible
    Right (Right (_ ** _ ** yielded ** (Refl, destination))) =>
      (undo ** Fired ne ke (LAdvance actor) tag checked ** MkL3R48NativeYield parent retired table tag checked Refl found yielded destination)

||| Original-side, purely structural classification of the closed birth
||| forest. No guard success, projected cut or endpoint equation is a field.
public export
record ExactSeedStructure {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  {first, last : SystemState name key value world error} (whole : Transitions first last) (withdrawn : List name) where
  constructor MkExactSeedStructure
  0 seedAlignedOriginal : AlignedTransitions name key world error value ne ke whole
  0 seedDisciplineOriginal : RegistrationDiscipline protocol ne whole
  0 seedInitiallyWellFormed : registryWellFormed @{ne} @{ke} first = True
  0 seedInitiallyEmpty : bindings (registry first) = []
  0 seedOriginalTotal : TraceComponentsTotal ne ke whole
  0 seedOriginalQuiet : quiet @{ne} @{ke} last = True
  0 seedKeptActive : (actor : name) -> supportedActiveAt @{ne} actor last = True -> Not (Elem actor withdrawn)
  0 seedBirthScopeAt : {action : Action name key value world error} -> (located : LocatedActionOccurrence action whole) ->
    ExactBirthScope ne withdrawn (MoreTransitions (locatedTransition located) (afterActionOccurrence located)) action

0 reachedWellFormed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> registryWellFormed @{ne} @{ke} first = True ->
  GuardLegalCut ne ke whole cut -> registryWellFormed @{ne} @{ke} cut = True
reachedWellFormed origin GuardOrigin = origin
reachedWellFormed {ne} {ke} _ (GuardReached {before} {after} {action} {tag} _ (CheckedGuardMove _ checked)) =
  checkedActionTargetValid ne ke action before after tag checked

0 currentProviderFrame : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn ->
  {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} -> L3R61PrefixPlan ne ke whole physical letters ->
  (suffix : Transitions cut last) -> appendTransitions physical suffix = whole ->
  (projected : ExactSeedPrefix model protocol withdrawn suffix letters) -> ExactProjectedProviders ne ke withdrawn suffix (seedCut projected)
currentProviderFrame {ne} {ke} model obs laws structure {physical} plan suffix split projected =
  MkExactProjectedProviders (seedCutShape projected)
    (exactMaskedRows model obs laws (exactFinalMask ne suffix) plan
      (physicalPrefixReached physical suffix split (seedAlignedOriginal structure)) (actualSeedCut projected) (seedCutWord projected))
    (reachedWellFormed (seedInitiallyWellFormed structure) (actualSeedCut projected)) (seedKeptActive structure)

0 proveProjectedBoundary : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, cut, middle, last, projected : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn ->
  (prior : Transitions first cut) -> (edge : Transition cut middle) -> (later : Transitions middle last) ->
  (0 split : appendTransitions prior (MoreTransitions edge later) = whole) ->
  {word : List (L3R61Forward whole)} -> L3R61PrefixPlan ne ke whole (appendTransitions prior (MoreTransitions edge NoTransitions)) word ->
  ExactCutProjection ne withdrawn later projected -> GuardLegalCut ne ke whole projected ->
  runExactLetters effect (keepExactOwners (exactFinalMask ne later)
    (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) word)) (encodePhysical model first) = encodePhysical model projected ->
  SeedActorProvides ne ke (actionOwner (transitionAction edge)) projected
proveProjectedBoundary {ne} {ke} model obs laws structure prior edge later split plan controls actual evaluated =
  exactSeedBoundary ne ke (actionOwner (transitionAction edge)) later controls
    (exactMaskedRows model obs laws (exactFinalMask ne later) plan
      (physicalPrefixReached (appendTransitions prior (MoreTransitions edge NoTransitions)) later
        (trans (appendTransitionsAssociative prior (MoreTransitions edge NoTransitions) later) split) (seedAlignedOriginal structure))
      actual evaluated (actionOwner (transitionAction edge)))
    (exactSourceBoundary edge (replace {p = OccursIn edge} split
      (l3r51OccursAfterAppend prior (MoreTransitions edge later) OccursHere)) (seedOriginalTotal structure))

0 nativeRetention : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {cut, last : SystemState name key value world error} -> (rest : Transitions cut last) ->
  AlignedTransitions name key world error value ne ke rest -> (action : Action name key value world error) ->
  (ExactKeepsHead ne withdrawn rest action -> KeepsNativeHead ne ke withdrawn rest action,
   KeepsNativeHead ne ke withdrawn rest action -> ExactKeepsHead ne withdrawn rest action)
nativeRetention _ _ _ _ _ (OInsert _ _ _) = (id, id)
nativeRetention _ _ _ _ _ (ORetire _) = (id, id)
nativeRetention _ _ _ _ _ (ORemove _) = (id, id)
nativeRetention ne ke _ _ aligned (LBegin actor) =
  (\kept => uncurry (\installed, active => MkFinalEpisodeAt installed active) (exactMaskCertificate ne ke actor aligned kept),
   \kept => exactMaskFromInstallation (finalEpisodeInstalled kept) (finalEpisodeActive kept))
nativeRetention ne ke _ _ aligned (LAdvance actor) =
  (\kept => uncurry (\installed, active => MkFinalEpisodeAt installed active) (exactMaskCertificate ne ke actor aligned kept),
   \kept => exactMaskFromInstallation (finalEpisodeInstalled kept) (finalEpisodeActive kept))
nativeRetention _ _ _ _ _ (LLeave _) = (id, id)
nativeRetention _ _ _ _ _ (LDivert _) = (id, id)
nativeRetention _ _ _ _ _ (LUnload _) = (id, id)

0 projectSeedFrame : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, cut, middle, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn ->
  (physical : Transitions first cut) -> {letters : List (L3R61Forward whole)} -> L3R61PrefixPlan ne ke whole physical letters ->
  (edge : Transition cut middle) -> (tail : Transitions middle last) ->
  (0 split : appendTransitions physical (MoreTransitions edge tail) = whole) -> l3r60NeutralCheck edge = True ->
  EffectStateRelated ke (projectEffectState @{ne} cut) (projectEffectState @{ne} middle) ->
  ExactSeedPrefix model protocol withdrawn (MoreTransitions edge tail) letters -> ExactSeedPrefix model protocol withdrawn tail letters
projectSeedFrame {name} {key} {world} {error} {value} {ne} {ke} {protocol} {cut} {middle} {last} {whole}
    model obs laws {withdrawn} structure physical plan edge tail split neutral sourceEffects previous =
  case alignedAppendSplit physical (MoreTransitions edge tail)
    (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (seedAlignedOriginal structure)) of
    (_, suffixAlign) => oneFrame edge split neutral previous suffixAlign (exactRegistrationSuffix ne protocol physical (MoreTransitions edge tail) split (seedDisciplineOriginal structure))
  where
    0 oneFrame : (actual : Transition cut middle) ->
      (0 split : appendTransitions physical (MoreTransitions actual tail) = whole) -> l3r60NeutralCheck actual = True ->
      ExactSeedPrefix model protocol withdrawn (MoreTransitions actual tail) letters ->
      AlignedTransitions name key world error value ne ke (MoreTransitions actual tail) ->
      RegistrationDiscipline protocol ne (MoreTransitions actual tail) -> ExactSeedPrefix model protocol withdrawn tail letters
    oneFrame _ split neutral previous (AlignedStep action tag checked _ aligned) (RegistrationDisciplineStep _ _ license later) =
      runFrame (exactProjectFrameHead ne ke protocol withdrawn tail aligned
         (reachedWellFormed (seedInitiallyWellFormed structure)
           (physicalPrefixReached physical (MoreTransitions (Fired ne ke action tag checked) tail) split (seedAlignedOriginal structure)))
         (seedOriginalQuiet structure) action tag checked neutral
         (currentProviderFrame model obs laws structure plan (MoreTransitions (Fired ne ke action tag checked) tail) split previous)
         (seedBirthScopeAt structure (MkLocatedActionOccurrence cut middle physical (Fired ne ke action tag checked) tail Refl split)) license)
      where
        0 runFrame : ExactFrameChoice ne ke protocol withdrawn tail (seedCut previous) action tag ->
          ExactSeedPrefix model protocol withdrawn tail letters
        runFrame (ExactFrameSkip omitted projectedFrame) = exactSeedFrameSkip model (seedAlignedOriginal structure) plan
          (Fired ne ke action tag checked) tail previous (omitted . snd (nativeRetention ne ke withdrawn tail aligned action)) projectedFrame
        runFrame (ExactFrameTake retained next projectedLicense safe effectFrame) =
          let 0 moved = CheckedGuardMove (replace {p = OccursIn (Fired {before = cut} {afterState = middle} ne ke action tag checked)} split
                (l3r51OccursAfterAppend physical (MoreTransitions (Fired ne ke action tag checked) tail) OccursHere)) (pickedChecked next) in
          exactSeedFrameKeep model (seedAlignedOriginal structure) plan (Fired ne ke action tag checked) tail previous (pickedCut next) moved
            safe (fst (nativeRetention ne ke withdrawn tail aligned action) retained) projectedLicense (pickedShape next) effectFrame
            (proveProjectedBoundary model obs laws structure physical (Fired ne ke action tag checked) tail split
              (L3R61PrefixFrame ne ke whole (Fired ne ke action tag checked) tail split neutral sourceEffects plan) (pickedShape next) (GuardReached (actualSeedCut previous) moved))

0 sameCaptureDictionaries : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  AlignedTransitions name key world error value ne ke whole -> (label : L3R61Forward whole) ->
  (forwardNameEq label = ne, forwardKeyEq label = ke)
sameCaptureDictionaries aligned label = case forwardCapture label of
  L3R61Matched _ _ _ _ _ _ _ _ _ native =>
    (trans (sym (cong physicalNameDict (nativeEdgeExact native))) (fst (locatedPhysicalDictionaries aligned (forwardOccurrence label))),
     trans (sym (cong physicalKeyDict (nativeEdgeExact native))) (snd (locatedPhysicalDictionaries aligned (forwardOccurrence label))))
  L3R61Landing _ _ _ _ _ _ _ _ _ _ landed =>
    (trans (sym (cong physicalNameDict landed)) (fst (locatedPhysicalDictionaries aligned (forwardOccurrence label))),
     trans (sym (cong physicalKeyDict landed)) (snd (locatedPhysicalDictionaries aligned (forwardOccurrence label))))

0 alignedAfterPhysical : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {action : Action name key value world error} -> AlignedTransitions name key world error value ne ke whole ->
  (located : LocatedActionOccurrence action whole) -> AlignedTransitions name key world error value ne ke (afterActionOccurrence located)
alignedAfterPhysical {ne} {ke} aligned (MkLocatedActionOccurrence _ _ pre edge tail _ split) =
  case alignedAppendSplit pre (MoreTransitions edge tail)
    (replace {p = AlignedTransitions _ _ _ _ _ ne ke} (sym split) aligned) of
    (_, AlignedStep _ _ _ _ suffix) => suffix

0 matchedAdvanceSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {before, afterState : SystemState name key value world error} ->
  {edge : Transition before afterState} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (native : L3R48NativeYield ne ke actor edge component view step rest accum) ->
  cursorSafeLabel {name} {key} {world} {error} {value} (LAdvance actor) (transitionTag edge) = True
matchedAdvanceSafe {name} {key} {world} {error} {value} {actor} native =
  replace {p = \tag => cursorSafeLabel {name} {key} {world} {error} {value} (LAdvance actor) tag = True}
    (sym (cong transitionTag (nativeEdgeExact native))) (case nativeDestination native of
      Left (_, tag, _) => rewrite tag in Refl
      Right (_ ** _ ** (_, tag, _)) => rewrite tag in Refl)

0 projectedLiveCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {withdrawn : List name} ->
  {before, afterState, final, projected : SystemState name key value world error} -> {edge : Transition before afterState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (native : L3R48NativeYield ne ke actor edge component view step rest accum) -> (tail : Transitions afterState final) ->
  AlignedTransitions name key world error value ne ke tail -> exactFinalMask ne tail actor = True ->
  ExactProjectedProviders ne ke withdrawn (MoreTransitions edge tail) projected -> GuardLiveCursor ne actor component view step rest projected
projectedLiveCursor {name} {key} {world} {error} {value} {ne} {ke} {actor} {withdrawn} {before} {projected} {edge} {component}
    {view} {step} {rest} {accum} native tail aligned kept frame =
  case exactLiveLookup (MkFiber component (nativeParent native) (nativeBit native) (nativeTable native) (Reloading (step :: rest) accum view))
      (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor bit
        (Just (MkFiber component (nativeParent native) (nativeBit native) (nativeTable native) (Reloading (step :: rest) accum view)))
        (lookupFiber @{ne} actor (registry projected))} beforeKept
        (exactProjectionByLookups (nativeSource native) Refl (providerShape frame actor)))
      (finalActiveRetained frame actor (snd (exactMaskCertificate ne ke actor aligned kept))) of
    (_ ** (found, ExactProjectedReloading)) => GuardCursorAt found
  where
    0 beforeKept : exactFinalMask ne (MoreTransitions edge tail) actor = True
    beforeKept = rewrite installedAtFound ne actor before
      (MkFiber component (nativeParent native) (nativeBit native) (nativeTable native) (Reloading (step :: rest) accum view)) (nativeSource native) in kept

0 alignedCapture : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  AlignedTransitions name key world error value ne ke whole -> (label : L3R61Forward whole) ->
  L3R61Capture ne ke (forwardActor label) (forwardOccurrence label) (forwardComponent label) (forwardView label)
    (forwardStep label) (forwardRest label) (forwardPriorUndo label)
alignedCapture {ne} {ke} aligned label = case sameCaptureDictionaries aligned label of
  (sameNe, sameKe) => replace {p = \keyEq => L3R61Capture ne keyEq (forwardActor label) (forwardOccurrence label)
    (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) (forwardPriorUndo label)} sameKe
    (replace {p = \nameEq => L3R61Capture nameEq (forwardKeyEq label) (forwardActor label) (forwardOccurrence label)
      (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) (forwardPriorUndo label)} sameNe (forwardCapture label))

0 projectSeedAdvance : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> ExactSeedModel model ->
  {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn ->
  (label : L3R61Forward whole) -> (0 sameKey : forwardKeyEq label = ke) -> {letters : List (L3R61Forward whole)} ->
  L3R61PrefixPlan ne ke whole (beforeActionOccurrence (forwardOccurrence label)) letters ->
  ExactSeedPrefix model protocol withdrawn (MoreTransitions (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label))) letters ->
  ExactSeedPrefix model protocol withdrawn (afterActionOccurrence (forwardOccurrence label)) (letters ++ [label])
projectSeedAdvance {name} {key} {world} {error} {value} {ne} {ke} {protocol} {last} {whole} model obs laws callbacks {withdrawn} structure label sameKey plan previous =
  runCapture (alignedCapture (seedAlignedOriginal structure) label)
  where
    0 suffixAligned : AlignedTransitions name key world error value ne ke (afterActionOccurrence (forwardOccurrence label))
    suffixAligned = alignedAfterPhysical (seedAlignedOriginal structure) (forwardOccurrence label)

    0 projectedFrame : ExactProjectedProviders ne ke withdrawn
      (MoreTransitions (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label))) (seedCut previous)
    projectedFrame = currentProviderFrame model obs laws structure plan
      (MoreTransitions (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label)))
      (actionOccurrenceDecomposition (forwardOccurrence label)) previous

    0 advanceChoice :
      KeepsNativeHead ne ke withdrawn (afterActionOccurrence (forwardOccurrence label)) (transitionAction (locatedTransition (forwardOccurrence label))) ->
      FinalEpisodeAt ne ke (forwardActor label) (afterActionOccurrence (forwardOccurrence label))
    advanceChoice kept = replace {p = KeepsNativeHead ne ke withdrawn (afterActionOccurrence (forwardOccurrence label))}
      (locatedAction (forwardOccurrence label)) kept

    0 keepAdvance : exactFinalMask ne (afterActionOccurrence (forwardOccurrence label)) (forwardActor label) = True ->
      KeepsNativeHead ne ke withdrawn (afterActionOccurrence (forwardOccurrence label)) (transitionAction (locatedTransition (forwardOccurrence label)))
    keepAdvance kept = replace {p = KeepsNativeHead ne ke withdrawn (afterActionOccurrence (forwardOccurrence label))}
      (sym (locatedAction (forwardOccurrence label)))
      (uncurry (\installed, active => MkFinalEpisodeAt installed active) (exactMaskCertificate ne ke (forwardActor label) suffixAligned kept))

    0 skip : (tag : RuleTag) ->
      (0 check : checkedApplyAction @{ne} @{ke} (LAdvance (forwardActor label)) (actionBeforeState (forwardOccurrence label)) =
        Just (tag, actionAfterState (forwardOccurrence label))) ->
      locatedTransition (forwardOccurrence label) = Fired {before = actionBeforeState (forwardOccurrence label)}
        {afterState = actionAfterState (forwardOccurrence label)} ne ke (LAdvance (forwardActor label)) tag check ->
      exactFinalMask ne (afterActionOccurrence (forwardOccurrence label)) (forwardActor label) = False ->
      ExactSeedPrefix model protocol withdrawn (afterActionOccurrence (forwardOccurrence label)) (letters ++ [label])
    skip tag check same dropped = exactSeedAdvanceSkip model (seedAlignedOriginal structure) label plan (afterActionOccurrence (forwardOccurrence label)) previous
      (\kept => uninhabited (trans (sym dropped) (exactMaskFromInstallation
        (finalEpisodeInstalled (advanceChoice kept)) (finalEpisodeActive (advanceChoice kept))))) dropped
      (exactAdvanceCutProjection ne ke (LAdvance (forwardActor label)) tag check (afterActionOccurrence (forwardOccurrence label))
        (replace {p = \edge => ExactCutProjection ne withdrawn (MoreTransitions edge (afterActionOccurrence (forwardOccurrence label))) (seedCut previous)}
          same (seedCutShape previous)) (\_,_ => Refl)
        (exactOmitLifecycle ne ke (LAdvance (forwardActor label)) tag Refl check (afterActionOccurrence (forwardOccurrence label))
          (replace {p = \edge => ExactCutProjection ne withdrawn (MoreTransitions edge (afterActionOccurrence (forwardOccurrence label))) (seedCut previous)}
            same (seedCutShape previous)) dropped))

    0 runCapture : L3R61Capture ne ke (forwardActor label) (forwardOccurrence label) (forwardComponent label) (forwardView label)
        (forwardStep label) (forwardRest label) (forwardPriorUndo label) ->
      ExactSeedPrefix model protocol withdrawn (afterActionOccurrence (forwardOccurrence label)) (letters ++ [label])
    runCapture (L3R61Matched _ _ _ _ _ _ _ _ _ native) with (exactFinalMask ne (afterActionOccurrence (forwardOccurrence label)) (forwardActor label)) proof mask
      runCapture (L3R61Matched _ _ _ _ _ _ _ _ _ native) | False = skip (nativeTag native) (nativeChecked native) (nativeEdgeExact native) mask
      runCapture (L3R61Matched _ _ _ _ _ _ _ _ _ native) | True =
        let 0 next = exactRebuildNonemptyAdvance ne ke (forwardActor label) native (afterActionOccurrence (forwardOccurrence label)) suffixAligned mask
              (reachedWellFormed (seedInitiallyWellFormed structure)
                (physicalPrefixReached (beforeActionOccurrence (forwardOccurrence label))
                  (MoreTransitions (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label)))
                  (actionOccurrenceDecomposition (forwardOccurrence label)) (seedAlignedOriginal structure)))
              (seedOriginalQuiet structure) projectedFrame (physicalHeadTotal callbacks label)
            0 moved = moveAtCheckedCut (snd (locatedPhysicalMove (seedAlignedOriginal structure) (forwardOccurrence label)))
              (trans (pickedChecked next) (cong (\tag => Just (tag, pickedCut next)) (sym (cong transitionTag (nativeEdgeExact native))))) in
          exactSeedAdvanceKeep model (seedAlignedOriginal structure) label plan (afterActionOccurrence (forwardOccurrence label)) previous (keepAdvance mask) mask
            (pickedCut next) moved (matchedAdvanceSafe native) (pickedShape next)
            (projectedHeadReadback callbacks label (seedPrefixWord previous) (seedPrefixSafe previous) (seedAlphabetInclusion previous)
              (matchedAdvanceSafe native) moved
              (projectedLiveCursor native (afterActionOccurrence (forwardOccurrence label)) suffixAligned mask projectedFrame))
            (\evaluated => replace {p = \action => SeedActorProvides ne ke (actionOwner action) (pickedCut next)} (locatedAction (forwardOccurrence label))
              (proveProjectedBoundary model obs laws structure (beforeActionOccurrence (forwardOccurrence label))
                (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label))
                (actionOccurrenceDecomposition (forwardOccurrence label)) (L3R61PrefixAdvance ne ke whole label sameKey plan)
                (pickedShape next) (GuardReached (actualSeedCut previous) moved) evaluated))
    runCapture (L3R61Landing _ _ _ _ _ _ _ _ _ native same) =
      skip LDivertTag (landingChecked native) same (discardLanding native)
      where
        0 discardLanding : {parent : Parent name} -> {bit : Bool} -> {table : OwnedTable key value (componentProvisions (forwardComponent label))} ->
          L3R60LandingCapture ne ke (forwardActor label) (actionBeforeState (forwardOccurrence label)) (actionAfterState (forwardOccurrence label))
            (forwardComponent label) parent bit table (forwardPriorUndo label) (forwardView label) (forwardStep label) (forwardRest label) ->
          exactFinalMask ne (afterActionOccurrence (forwardOccurrence label)) (forwardActor label) = False
        discardLanding landing with (exactFinalMask ne (afterActionOccurrence (forwardOccurrence label)) (forwardActor label)) proof mask
          discardLanding landing | False = Refl
          discardLanding landing | True = void (exactMaskNoUnloading (forwardActor label) suffixAligned mask
            (rewrite landingDestination landing in Refl))

0 projectSeedClose : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) ->
  {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn ->
  (closing : L3R60Unload whole) -> unloadNameEq closing = ne -> unloadKeyEq closing = ke ->
  {letters, selected, complement : List (L3R61Forward whole)} -> L3R61Partition (unloadActor closing) letters selected complement ->
  L3R61PrefixPlan ne ke whole (beforeActionOccurrence (unloadAt closing)) letters ->
  ExactSeedPrefix model protocol withdrawn (MoreTransitions (locatedTransition (unloadAt closing)) (afterActionOccurrence (unloadAt closing))) letters ->
  ExactSeedPrefix model protocol withdrawn (afterActionOccurrence (unloadAt closing)) complement
projectSeedClose {name} {key} {world} {error} {value} {protocol} model {withdrawn} structure closing Refl Refl partitioned plan previous =
  exactSeedCloseSkip model (seedAlignedOriginal structure) closing plan (afterActionOccurrence (unloadAt closing)) partitioned previous stopped
    (exactAdvanceCutProjection (unloadNameEq closing) (unloadKeyEq closing) (LUnload (unloadActor closing)) LUnloadTag (unloadEquation (unloadNative closing))
      (afterActionOccurrence (unloadAt closing)) frameHere (\_,_ => Refl)
      (exactOmitLifecycle (unloadNameEq closing) (unloadKeyEq closing) (LUnload (unloadActor closing)) LUnloadTag Refl (unloadEquation (unloadNative closing))
        (afterActionOccurrence (unloadAt closing)) frameHere (exactMaskUninstalled (unloadNameEq closing) (unloadActor closing) (afterActionOccurrence (unloadAt closing)) stopped)))
  where
    0 stopped : installedAt @{unloadNameEq closing} (unloadActor closing) (actionAfterState (unloadAt closing)) = False
    stopped = snd (snd (lUnloadBoundary (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing)
      (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing)) LUnloadTag
      (checkedActionProjects (unloadNameEq closing) (unloadKeyEq closing) (LUnload (unloadActor closing))
        (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing)) LUnloadTag (unloadEquation (unloadNative closing)))))

    0 frameHere : ExactCutProjection (unloadNameEq closing) withdrawn
      (MoreTransitions (unloadTransition (unloadNative closing)) (afterActionOccurrence (unloadAt closing))) (seedCut previous)
    frameHere = replace {p = \edge => ExactCutProjection (unloadNameEq closing) withdrawn
      (MoreTransitions edge (afterActionOccurrence (unloadAt closing))) (seedCut previous)} (unloadEdge closing) (seedCutShape previous)

||| The physical R61 plan is structurally shorter at each recursive call.
||| Every retained edge is checked on the actual growing projected tape;
||| neither an ambient match nor a winning or closing-free seed is given.
export
0 constructExactSeedPrefix : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> ExactSeedModel model ->
  {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn ->
  {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  L3R61PrefixPlan ne ke whole physical letters -> (suffix : Transitions cut last) ->
  (0 split : appendTransitions physical suffix = whole) -> ExactSeedPrefix model protocol withdrawn suffix letters
constructExactSeedPrefix model obs laws callbacks {withdrawn} structure (L3R61PrefixStart _ _ _) suffix split =
  replace {p = \t => ExactSeedPrefix model protocol withdrawn t []} (sym split)
    (exactSeedOrigin model withdrawn (seedInitiallyEmpty structure))
constructExactSeedPrefix {protocol} model obs laws callbacks {withdrawn} structure
    (L3R61PrefixFrame _ _ _ {physical} {letters} edge remaining occurrence neutral sourceEffects previous) suffix split =
  replace {p = \t => ExactSeedPrefix model protocol withdrawn t letters}
    (sym (exactResidualSuffix physical edge suffix remaining split occurrence))
    (projectSeedFrame model obs laws structure physical previous edge remaining occurrence neutral sourceEffects
      (constructExactSeedPrefix model obs laws callbacks structure previous (MoreTransitions edge remaining) occurrence))
constructExactSeedPrefix {protocol} model obs laws callbacks {withdrawn} structure
    (L3R61PrefixAdvance _ _ _ {letters} label sameKey previous) suffix split =
  replace {p = \t => ExactSeedPrefix model protocol withdrawn t (letters ++ [label])}
    (sym (exactResidualSuffix (beforeActionOccurrence (forwardOccurrence label)) (locatedTransition (forwardOccurrence label))
      suffix (afterActionOccurrence (forwardOccurrence label)) split (actionOccurrenceDecomposition (forwardOccurrence label))))
    (projectSeedAdvance model obs laws callbacks structure label sameKey previous
      (constructExactSeedPrefix model obs laws callbacks structure previous
        (MoreTransitions (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label)))
        (actionOccurrenceDecomposition (forwardOccurrence label))))
constructExactSeedPrefix {protocol} model obs laws callbacks {withdrawn} structure
    (L3R61PrefixClose _ _ _ {complement} closing sameNe sameKe partitioned _ _ previous) suffix split =
  replace {p = \t => ExactSeedPrefix model protocol withdrawn t complement}
    (sym (exactResidualSuffix (beforeActionOccurrence (unloadAt closing)) (locatedTransition (unloadAt closing))
      suffix (afterActionOccurrence (unloadAt closing)) split (actionOccurrenceDecomposition (unloadAt closing))))
    (projectSeedClose model structure closing sameNe sameKe partitioned previous
      (constructExactSeedPrefix model obs laws callbacks structure previous
        (MoreTransitions (locatedTransition (unloadAt closing)) (afterActionOccurrence (unloadAt closing)))
        (actionOccurrenceDecomposition (unloadAt closing))))

||| The physical closing-free source seed with its exact original effects
||| and the seed-to-original literal action occurrence inclusion. The
||| prefix also carries the actual word, cursor safety and local licenses.
public export
record ExactSourceSeed {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {first, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) (withdrawn : List name) where
  constructor MkExactSourceSeed
  0 sourceRetainedLetters : List (L3R61Forward whole)
  exactProjectedSeed : ExactSeedPrefix model protocol withdrawn (NoTransitions {state = last}) sourceRetainedLetters
  0 sourceToSeedEffects : EffectStateRelated ke (projectEffectState @{ne} last) (projectEffectState @{ne} (seedCut exactProjectedSeed))

||| Actual source-to-seed physical deletion under full exact Def. 19.
||| The retained native execution is constructed by rechecking its legal
||| steps on the real projected cuts. Its exact full-Γ endpoint agreement
||| follows from mask exhaustion, not from an assumed seed endpoint.
export
0 constructExactSourceSeed : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> ExactSeedModel model ->
  {withdrawn : List name} -> ExactSeedStructure ne ke protocol whole withdrawn -> ExactSourceSeed {protocol} model withdrawn
constructExactSourceSeed {name} {key} {world} {error} {value} {ne} {ke} {protocol} {first} {last} {whole} {stage} {effect}
    model obs laws callbacks {withdrawn} structure =
  case exactOriginalInventory ne ke whole (seedInitiallyEmpty structure) (seedAlignedOriginal structure) model obs laws of
    (letters ** (inventory, actual)) => finish letters inventory actual
      (constructExactSeedPrefix model obs laws callbacks structure (prefixPlan inventory) NoTransitions (appendZero whole))
  where
    0 appendZero : {a, b : SystemState name key value world error} -> (path : Transitions a b) -> appendTransitions path NoTransitions = path
    appendZero NoTransitions = Refl
    appendZero (MoreTransitions edge later) = cong (MoreTransitions edge) (appendZero later)

    0 finish : (letters : List (L3R61Forward whole)) -> L3R62Inventory ne ke whole whole letters -> GuardLegalCut ne ke whole last ->
      (seed : ExactSeedPrefix model protocol withdrawn (NoTransitions {state = last}) letters) -> ExactSourceSeed {protocol} model withdrawn
    finish letters inventory actual seed = MkExactSourceSeed letters seed
      (exactMaskedEndpoint model obs laws inventory (seedOriginalQuiet structure) actual (actualSeedCut seed)
        (trans (sym (cong (\w => runExactLetters effect w (encodePhysical model first))
          (sameMaskOnWord (exactFinalMask ne (NoTransitions {state = last})) (\actor => supportedActiveAt @{ne} actor last)
            (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)
            (\letter, _ => exactFinalMaskEnd ne last (letterOwner letter))))) (seedCutWord seed)))
