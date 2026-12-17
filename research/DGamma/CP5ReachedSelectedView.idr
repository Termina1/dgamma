module DGamma.CP5ReachedSelectedView

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalAdvanceOrigin

import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceCapital

import DGamma.CP5CanonicalSelectedMetadata

import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5ExactSelectedPrograms

import DGamma.CP5L3R52InstalledPayload
import DGamma.CP5L3R52QuietProviderSelection
import DGamma.CP5L3R52OriginalEndpointProvider
import DGamma.CP5L3R52ViewLookupAt
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5ReachedSelectedSupport
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On a no-unload word the provider named in an actually installed view
||| is selected at the quiet endpoint. Payloads are not compared to those
||| of another tape. Defs. 45/46 and Lemma 70.
export
0 reachedCommittedSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, cut, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  registryWellFormed @{ne} @{ke} initial = True -> quiet @{ne} @{ke} final = True ->
  (prior : Transitions initial cut) -> (tail : Transitions cut final) -> appendTransitions prior tail = tape ->
  (actor : name) -> installedAt @{ne} actor cut = True ->
  {providers : List name} -> (snapshot : CommittedSnapshot name key world error value ne actor providers cut) ->
  (wanted : key) -> (position : Elem wanted (dependencies (componentDependencies (fiberComponent (committedFiber snapshot))))) ->
  providerOf @{ne} @{ke} {value} {world} {error} wanted (registry final) =
    Just (l3r52ViewProviderAt (committedView snapshot) position)
reachedCommittedSelection {name} {key} {world} {error} {value} {ne} {ke} {final} word safe valid settled
    prior tail split actor live {providers} snapshot wanted position =
  case alignedAppendSplit prior tail
    (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (wordAligned word)) of
    (earlier, later) =>
      case l3r52InstalledPayload ne ke actor tail later
        (o19InstalledNoUnloadTrace ne ke actor tail later
          (snd (o19NoUnloadAppendSplit actor prior tail (replace {p = NoParentUnload actor} (sym split)
            (reachedWordNoUnload actor word safe)))) live)
        (alignedTraceWellFormedEnd ne ke prior earlier valid) providers snapshot wanted
        (l3r52ViewProviderAt (committedView snapshot) position) (l3r52ViewLookupAt ke (committedView snapshot)
          (uniqueDependencies (componentDependencies (fiberComponent (committedFiber snapshot)))) position) of
        (provided ** (_, native)) => fst (l3r52QuietProviderSelection ne ke final settled (finalProviderWellFormed native)
          (l3r52ViewProviderAt (committedView snapshot) position) wanted (finalProviderSnapshot native))

||| Equality of committed name vectors is literal at each dependency slot.
export
0 reachedSameView : {name, key : Type} -> {deps : List key} ->
  (left, right : View name deps) ->
  ((wanted : key) -> (slot : Elem wanted deps) -> l3r52ViewProviderAt left slot = l3r52ViewProviderAt right slot) ->
  left = right
reachedSameView EmptyView EmptyView agree = Refl
reachedSameView {deps = wanted :: _} (ProviderView first left) (ProviderView second right) agree =
  cong2 ProviderView (agree wanted Here) (reachedSameView left right (\key, slot => agree key (There slot)))

||| Readbacks of unilateral committed choices, paired by the derived
||| equality of provider selection (not by equality of stored payloads).
export
0 reachedSelectionSameView :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  {deps : List key} -> (seedView, selectedView : View name deps) ->
  ((wanted : key) -> (slot : Elem wanted deps) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endL) =
    Just (l3r52ViewProviderAt seedView slot)) ->
  ((wanted : key) -> (slot : Elem wanted deps) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endR) =
    Just (l3r52ViewProviderAt selectedView slot)) -> seedView = selectedView
reachedSelectionSameView frame seedView selectedView seedRead selectedRead = reachedSameView seedView selectedView
  (\wanted, slot => justInjective (trans (sym (reachedSelectionProviderForward frame wanted
    (l3r52ViewProviderAt seedView slot) (seedRead wanted slot))) (selectedRead wanted slot)))

||| Use the actual advance occurrence to find the start of the installed
||| suffix and hence read the reached cursor's declared provider choices.
export
0 reachedAdvanceChoice :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  registryWellFormed @{ne} @{ke} initial = True -> quiet @{ne} @{ke} final = True ->
  {actor : name} -> {component : Component key value world error} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (cursor : NativeAdvanceOrigin ne ke actor tape component remaining) ->
  (wanted : key) -> (slot : Elem wanted (dependencies (componentDependencies component))) ->
  providerOf @{ne} @{ke} {value} {world} {error} wanted (registry final) = Just (l3r52ViewProviderAt (originView cursor) slot)
reachedAdvanceChoice {ne} {ke} {tape} word safe valid settled {actor} {component} {remaining}
    (MkNativeAdvanceOrigin before afterState tag _ checked occurs p b t u v found) wanted slot =
  case splitSelectedEdge tape (Fired ne ke (LAdvance actor) tag checked) occurs of
    (prior ** suffix ** split) => reachedCommittedSelection word safe valid settled prior
      (MoreTransitions (Fired ne ke (LAdvance actor) tag checked) suffix) split actor
      (installedAtFound ne actor before (MkFiber component p b t (Reloading remaining u v)) found)
      (MkCommittedSnapshot (MkFiber component p b t (Reloading remaining u v)) found v Refl Refl) wanted slot

||| Same component and remaining program give the same ambient action
||| once both actual committed views are read. Only this one iterator's
||| generators, not a native independence certificate, are transported.
export
0 reachedSameAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  {actor : name} -> {component : Component key value world error} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  NativeAdvanceOrigin ne ke actor left component remaining ->
  (chosen : NativeAdvanceOrigin ne ke actor right component remaining) ->
  OccurrenceCapital left (Fired {before = advanceBefore chosen} {afterState = advanceAfter chosen}
    ne ke (LAdvance actor) (advanceRule chosen) (advanceCheck chosen))
reachedSameAdvance {name} {key} {world} {error} {value} {ne} {ke} {ids} frame {actor} {component} {remaining}
  seed@(MkNativeAdvanceOrigin old beforeL tagL tagExactL ranL atL pL bL tL uL vL foundL)
  chosen@(MkNativeAdvanceOrigin new afterState tagR tagExactR ranR atR pR bR tR uR vR foundR) =
  finish tagR (trans tagExactL (sym tagExactR)) ranR (reachedSelectionSameView frame vL vR
    (reachedAdvanceChoice (physicalWordL ids) (seedSafe frame) (selectionValid frame) (seedSettled frame) seed)
    (reachedAdvanceChoice (physicalWordR ids) (candidateSafe frame) (selectionValid frame) (candidateSettled frame) chosen))
  where
    0 finish : (rule : RuleTag) -> tagL = rule ->
      (ran : checkedApplyAction @{ne} @{ke} (LAdvance actor) new = Just (rule, afterState)) ->
      vL = vR -> OccurrenceCapital left (Fired {before = new} {afterState} ne ke (LAdvance actor) rule ran)
    finish _ Refl ran same = MkOccurrenceCapital old beforeL (Fired ne ke (LAdvance actor) tagL ranL) atL
      (recheckedAdvanceReplay ne ke actor tagL ranL ran
        (MkAdvanceCursorPair component pL pR bL bR tL tR remaining uL uR vL foundL
          (replace {p = \v => lookupFiber @{ne} actor (registry new) =
            Just (MkFiber component pR bR tR (Reloading remaining uR v))} (sym same) foundR)))

||| The selected iterator has a real same-cursor seed occurrence. IDs
||| establish support and immutable metadata; the literal cursor chooses
||| the exact callback in the seed's reached spine, not a ready-made winner.
export
0 reachedSelectionAdvanceCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR, before, afterState : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  (actor : name) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  OccursIn (Fired {before} {afterState} ne ke (LAdvance actor) tag checked) right ->
  OccurrenceCapital left (Fired {before} {afterState} ne ke (LAdvance actor) tag checked)
reachedSelectionAdvanceCapital {name} {key} {world} {error} {value} {ne} {ke} {initial} {endL} {left} {right}
    {before} {afterState} {ids} frame actor tag checked happens =
  case splitSelectedEdge right edge happens of
    (prior ** suffix ** split) => case candidateIDPeerBack ids
        (MkLocatedActionOccurrence before afterState prior edge suffix Refl split) of
      (peer ** _ ** _) => connect prior (MoreTransitions edge suffix) split
        (selectedAdvanceActive actor (physicalWordL ids) (seedSafe frame) (seedSettled frame) peer)
        (readAdvanceSource ne ke actor tag checked)
  where
    0 edge : Transition before afterState
    edge = Fired ne ke (LAdvance actor) tag checked

    0 literals : (cursorSafeLabel (the (Action name key value world error) (LAdvance actor)) tag = True, LiteralCursors ne before)
    literals = cursorAtOccurrence (physicalWordR ids) (candidateSafe frame) (literalCursorsEmpty ne initial (selectionEmpty frame)) edge happens

    0 connect : (prior : Transitions initial before) -> (tail : Transitions before endR) -> appendTransitions prior tail = right ->
      L3R65ActiveRow ne endL actor -> ReloadingAt ne actor before -> OccurrenceCapital left edge
    connect prior tail split (MkL3R65ActiveRow c pL bL tL uL vL seedFound)
        (MkReloadingAt d pR bR tR program uR vR current) = visit d
      (cong snd (reachedSelectedMetadata ids (seedFresh frame) (selectionEmpty frame) prior tail split actor
        (MkFiber c pL bL tL (Active uL vL)) (MkFiber d pR bR tR (Reloading program uR vR)) seedFound current))
      tR program uR vR current
      where
        0 body : L3R48OriginalUndo ne ke actor left c pL bL tL uL vL
        body = l3r48ReadOriginalUndo ne ke actor left (wordAligned (physicalWordL ids))
          (selectionEmpty frame) c pL bL tL uL vL seedFound

        0 visit : (component : Component key value world error) -> c = component ->
          (table : OwnedTable key value (componentProvisions component)) ->
          (rem : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
          (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
          (view : View name (dependencies (componentDependencies component))) ->
          lookupFiber @{ne} actor (registry before) = Just (MkFiber component pR bR table (Reloading rem undo view)) ->
          OccurrenceCapital left edge
        visit _ Refl table [] undo view found =
          case checkedAdvanceOrigin ne ke actor tag checked happens (fst literals) c pR bR table undo view [] found of
            (new ** Refl) => reachedSameAdvance frame (originalEmptyAdvanceOrigin body
              (emptyCursorStartsEmpty (snd literals actor (MkFiber c pR bR table (Reloading [] undo view)) found) Refl)) new
        visit _ Refl table (step :: rest) undo view found =
          case checkedAdvanceOrigin ne ke actor tag checked happens (fst literals) c pR bR table undo view (step :: rest) found of
            (new ** Refl) => reachedSameAdvance frame (originalYieldAtSuffix body
              (literalSuffix (snd literals actor (MkFiber c pR bR table (Reloading (step :: rest) undo view)) found))) new
