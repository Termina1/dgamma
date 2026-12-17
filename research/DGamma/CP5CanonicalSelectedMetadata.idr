module DGamma.CP5CanonicalSelectedMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalAdvanceOrigin
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ReadOriginalUndo

import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalSelectedControlCapital
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R36NativeActionOccurs
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 selectedNativeTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {first : GuardSlot name key world error value} ->
  {rest : List (GuardSlot name key world error value)} -> {0 empty : bindings (registry initial) = []} ->
  {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue ->
  CertifiedActionTrace name key world error value ne ke initial
selectedNativeTape selected = wordExecution (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected))))

||| Split an actual occurrence while keeping both endpoints definitionally
||| those of the selected edge. Prefix reconstruction introduces no guard.
export
0 splitSelectedEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end, before, afterState : SystemState name key value world error} ->
  (trace : Transitions initial end) -> (step : Transition before afterState) -> OccursIn step trace ->
  (prior : Transitions initial before ** tail : Transitions afterState end ** appendTransitions prior (MoreTransitions step tail) = trace)
splitSelectedEdge NoTransitions step none = void (noOccurrenceInEmpty none)
splitSelectedEdge (MoreTransitions edge tail) _ OccursHere = (NoTransitions ** tail ** Refl)
splitSelectedEdge (MoreTransitions edge tail) selected (OccursLater later) = case splitSelectedEdge tail selected later of
  (prior ** after ** split) => (MoreTransitions edge prior ** after ** cong (MoreTransitions edge) split)

||| A candidate cut's immutable metadata is authenticated by its real
||| insertion. Reading that ID in the common alphabet finds an actual
||| reference birth with the same metadata. Right source raw uniqueness
||| identifies it with any actual reference resident's birth; candidate raw
||| uniqueness is not needed for this particular comparison.
export
0 selectedLookupMetadata : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (chosen : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> OccursIn step (certifiedTrace (selectedNativeTape chosen)) ->
  (actor : name) -> (candidate, reference : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry before) = Just candidate -> lookupFiber @{ne} actor (registry endR) = Just reference ->
  (fiberParent candidate, fiberComponent candidate) = (fiberParent reference, fiberComponent reference)
selectedLookupMetadata {name} {key} {world} {error} {value} ne ke protocol initial {endR} {right} roster native first rest exact {empty} chosen
  step occurs actor candidate reference candidateFound rightFound = case splitSelectedEdge (certifiedTrace (selectedNativeTape chosen)) step occurs of
    (prior ** tail ** split) => compare (rawMetadataBirthAtPrefix name key world error value ne ke
      (certifiedTrace (selectedNativeTape chosen)) prior (MoreTransitions step tail) split
      (prefixAligned prior tail split) empty actor candidate candidateFound)
  where
    0 prefixAligned : (prior : Transitions initial before) -> (tail : Transitions afterState (certifiedFinal (selectedNativeTape chosen))) ->
      appendTransitions prior (MoreTransitions step tail) = certifiedTrace (selectedNativeTape chosen) ->
      AlignedTransitions name key world error value ne ke prior
    prefixAligned prior tail split = fst (alignedAppendSplit prior (MoreTransitions step tail)
      (replace {p = AlignedTransitions name key world error value ne ke} (sym split)
        (wordAligned (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots chosen))))))))

    0 compare : LocatedActionOccurrence (OInsert actor (fiberParent candidate) (fiberComponent candidate))
      (certifiedTrace (selectedNativeTape chosen)) ->
      (fiberParent candidate, fiberComponent candidate) = (fiberParent reference, fiberComponent reference)
    compare actual = case decodedSelectedAction ne ke protocol initial roster first rest exact chosen (l3r36NativeActionOccurs actual) of
      (slot ** (present, action)) => uniqueRawBirthMetadata name key world error value ne ke right (nativeRightUnique native) actor
        (fiberParent candidate) (fiberParent reference) (fiberComponent candidate) (fiberComponent reference)
        (retirementOccurrenceLocated name key world error value right (OInsert actor (fiberParent candidate) (fiberComponent candidate))
          (replace {p = \a => ActionOccurs a right} action (commonGuardSlotOrigin ne roster present)))
        (rawMetadataBirthAtPrefix name key world error value ne ke right right NoTransitions (currentBirthTraceAppendEmpty name key world error value right)
          (replayAligned (nativeRightReplay native)) empty actor reference rightFound)

export
0 selectedActiveOriginal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (chosen : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  (action : Action name key value world error) -> isLifecycleAction action = True ->
  ActionOccurs action (certifiedTrace (selectedNativeTape chosen)) -> L3R65ActiveRow ne endR (actionOwner action)
selectedActiveOriginal ne ke protocol initial roster native first rest exact chosen action life occurs =
  case decodedSelectedAction ne ke protocol initial roster first rest exact chosen occurs of
    (slot ** (present, label)) => replace {p = L3R65ActiveRow ne endR} (cong actionOwner label)
      (commonGuardLifecycleActive ne native roster present (trans (cong isLifecycleAction label) life))

||| The selected candidate's L-Advance is replayed through its actual source
||| lookup, exact program suffix, and the original Active row selected by
||| that very ID. Empty and nonempty paths use different native generators.
export
0 selectedAdvanceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (chosen : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  {before, afterState : SystemState name key value world error} -> (actor : name) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  OccursIn (Fired {before} {afterState} ne ke (LAdvance actor) tag checked) (certifiedTrace (selectedNativeTape chosen)) ->
  OccurrenceCapital right (Fired {before} {afterState} ne ke (LAdvance actor) tag checked)
selectedAdvanceCapital {name} {key} {world} {error} {value} ne ke protocol initial {endR} {right} roster native first rest exact {empty} chosen
  {before} {afterState} actor tag checked appears =
  case splitSelectedEdge (certifiedTrace (selectedNativeTape chosen)) edge appears of
    (prior ** tail ** split) => dispatch
      (selectedActiveOriginal ne ke protocol initial roster native first rest exact chosen (LAdvance actor) Refl
        (l3r36NativeActionOccurs (MkLocatedActionOccurrence before afterState prior edge tail Refl split)))
      (readAdvanceSource ne ke actor tag checked)
  where
    0 edge : Transition before afterState
    edge = Fired ne ke (LAdvance actor) tag checked

    0 licensed : LicensedGuardWord name key world error value protocol ne ke initial (guardRosterEdge ne (first :: rest))
      (slotLabel first rest) (selectedWord (selectedFromSlots chosen))
    licensed = selectedWitness (selectedFromSlots chosen)

    0 cursorAt : (cursorSafeLabel (the (Action name key value world error) (LAdvance actor)) tag = True, LiteralCursors ne before)
    cursorAt = cursorAtOccurrence (wordEvidence (checkedWordRun (nativeGuardWord licensed))) (nativeWordCursorSafety licensed)
      (literalCursorsEmpty ne initial empty) edge appears

    0 dispatch : L3R65ActiveRow ne endR actor -> ReloadingAt ne actor before -> OccurrenceCapital right edge
    dispatch (MkL3R65ActiveRow c parent bit table oldUndo oldView active)
      (MkReloadingAt cb cp retired dynamic remaining undo view found) = connect cb
        (cong snd (selectedLookupMetadata ne ke protocol initial roster native first rest exact chosen edge appears actor
          (MkFiber cb cp retired dynamic (Reloading remaining undo view)) (MkFiber c parent bit table (Active oldUndo oldView)) found active))
        dynamic remaining undo view found
      where
        0 original : L3R48OriginalUndo ne ke actor right c parent bit table oldUndo oldView
        original = l3r48ReadOriginalUndo ne ke actor right (replayAligned (nativeRightReplay native)) empty
          c parent bit table oldUndo oldView active

        0 connect : (component : Component key value world error) -> component = c ->
          (candidateTable : OwnedTable key value (componentProvisions component)) ->
          (program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
          (candidateUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
          (committed : View name (dependencies (componentDependencies component))) ->
          lookupFiber @{ne} actor (registry before) = Just (MkFiber component cp retired candidateTable (Reloading program candidateUndo committed)) ->
          OccurrenceCapital right edge
        connect _ Refl candidateTable [] candidateUndo committed at =
          case checkedAdvanceOrigin ne ke actor tag checked appears (fst cursorAt) c cp retired candidateTable candidateUndo committed [] at of
            (new ** Refl) => nativeEmptyOriginCapital ne ke (originalEmptyAdvanceOrigin original
              (emptyCursorStartsEmpty (snd cursorAt actor (MkFiber c cp retired candidateTable (Reloading [] candidateUndo committed)) at) Refl)) new
        connect _ Refl candidateTable (head :: tail) candidateUndo committed at =
          nativeSupportedAdvanceCapital ne ke actor right (replayAligned (nativeRightReplay native))
            (replayInitialWellFormed (nativeRightReplay native)) empty (replayIndependent (nativeRightReplay native)) original
            tag checked appears (fst cursorAt) cp retired candidateTable candidateUndo committed head tail at (snd cursorAt)

private
data ExactCheckedEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {before, afterState : SystemState name key value world error} ->
  Transition before afterState -> Type where
  EdgeAtDictionaries : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {before, afterState : SystemState name key value world error} ->
    (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    ExactCheckedEdge ne ke (Fired {before} {afterState} ne ke action tag checked)

private
0 readExactCheckedEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end, before, afterState : SystemState name key value world error} ->
  {trace : Transitions initial end} -> {word : List (Action name key value world error)} ->
  CanonicalWord ne ke word trace -> (step : Transition before afterState) -> OccursIn step trace -> ExactCheckedEdge ne ke step
readExactCheckedEdge WordEnd step none = void (noOccurrenceInEmpty none)
readExactCheckedEdge (WordStep action tag checked rest next) _ OccursHere = EdgeAtDictionaries action tag checked
readExactCheckedEdge (WordStep _ _ _ _ next) step (OccursLater later) = readExactCheckedEdge next step later

||| Every native selected occurrence has full replay capital in the original
||| right reference. Source licensing and effect generation are both checked
||| on actual edges; no adjacent-swap decomposition or fixed key order is
||| used here.
export
0 selectedCommonOccurrenceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (chosen : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  OccurrenceCapitalAt right (certifiedTrace (selectedNativeTape chosen))
selectedCommonOccurrenceCapital {name} {key} {world} {error} {value} ne ke protocol initial {right} roster native first rest exact {empty} chosen
  {before} {afterState} step here = inspect step here (readExactCheckedEdge (wordEvidence (checkedWordRun (nativeGuardWord licensed))) step here)
  where
    0 licensed : LicensedGuardWord name key world error value protocol ne ke initial (guardRosterEdge ne (first :: rest))
      (slotLabel first rest) (selectedWord (selectedFromSlots chosen))
    licensed = selectedWitness (selectedFromSlots chosen)

    0 run : (action : Action name key value world error) -> (tag : RuleTag) ->
      (ran : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
      (present : OccursIn (Fired {before} {afterState} ne ke action tag ran) (certifiedTrace (selectedNativeTape chosen))) ->
      OccurrenceCapital right (Fired {before} {afterState} ne ke action tag ran)
    run action@(OInsert _ _ _) tag ran present = selectedControlOccurrenceCapital ne ke protocol initial roster native first rest exact chosen
      (Fired ne ke action tag ran) present Refl
    run action@(ORetire _) tag ran present = selectedControlOccurrenceCapital ne ke protocol initial roster native first rest exact chosen
      (Fired ne ke action tag ran) present Refl
    run action@(ORemove _) tag ran present = selectedControlOccurrenceCapital ne ke protocol initial roster native first rest exact chosen
      (Fired ne ke action tag ran) present Refl
    run (LAdvance actor) tag ran present = selectedAdvanceCapital ne ke protocol initial roster native first rest exact chosen actor tag ran present
    run (LBegin actor) tag ran present = case splitSelectedEdge (certifiedTrace (selectedNativeTape chosen))
        (Fired ne ke (LBegin actor) tag ran) present of
      (prior ** tail ** split) => case decodedSelectedAction ne ke protocol initial roster first rest exact chosen
        (l3r36NativeActionOccurs (MkLocatedActionOccurrence before afterState prior (Fired ne ke (LBegin actor) tag ran) tail Refl split)) of
          (slot ** (member, label)) => capitalOfRecheckedBeginOccurrence ne ke actor (replayAligned (nativeRightReplay native))
            (replace {p = \a => ActionOccurs a right} label (commonGuardSlotOrigin ne roster member)) tag ran
    run action@(LDivert _) tag ran present = void (absurd (fst (cursorAtOccurrence
      (wordEvidence (checkedWordRun (nativeGuardWord licensed))) (nativeWordCursorSafety licensed)
      (literalCursorsEmpty ne initial empty) (Fired ne ke action tag ran) present)))
    run action@(LLeave _) tag ran present = void (absurd (fst (cursorAtOccurrence
      (wordEvidence (checkedWordRun (nativeGuardWord licensed))) (nativeWordCursorSafety licensed)
      (literalCursorsEmpty ne initial empty) (Fired ne ke action tag ran) present)))
    run action@(LUnload _) tag ran present = void (absurd (fst (cursorAtOccurrence
      (wordEvidence (checkedWordRun (nativeGuardWord licensed))) (nativeWordCursorSafety licensed)
      (literalCursorsEmpty ne initial empty) (Fired ne ke action tag ran) present)))

    0 inspect : (step : Transition before afterState) -> OccursIn step (certifiedTrace (selectedNativeTape chosen)) ->
      ExactCheckedEdge ne ke step -> OccurrenceCapital right step
    inspect _ present (EdgeAtDictionaries action tag ran) = run action tag ran present

||| A successfully selected nonempty common word satisfies the full native
||| Definition 60, inherited from the real right original via occurrence
||| coverage. This is not a guard or a semantic-independence assumption on
||| the candidate supplied to the normalizer.
export
0 selectedCommonIndependent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (chosen : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  TraceIndependent name key world error value ke (certifiedTrace (selectedNativeTape chosen))
selectedCommonIndependent ne ke protocol initial roster native first rest exact chosen = independenceFromOccurrenceCapital ke
  (selectedCommonOccurrenceCapital ne ke protocol initial roster native first rest exact chosen)
  (replayIndependent (nativeRightReplay native))
