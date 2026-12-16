module DGamma.CP5L3R61PrependReloadingSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48DivertUnloads
import DGamma.CP5L3R48InstalledAction
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FramePath
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61AdvanceStamp
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R61NoUnloadingBeforeReload
import DGamma.CP5L3R61PrependCapturedPath
import DGamma.CP5L3R61ReadIterBeforeReload
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read every earlier capture on a continuously installed physical span
||| whose real right boundary is still Reloading. Foreign/Retire are paths;
||| each own Advance must be one real Iter and consumes one literal head.
||| Attach these captures to the exact supplied boundary block, for example
||| the singleton already produced at a real terminal landing.
public export
0 l3r61PrependReloadingSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cut, boundary, terminal, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {inside : Transitions cut boundary} -> (prior : Transitions first cut) -> (afterSpan : Transitions boundary last) ->
  (0 split : appendTransitions prior (appendTransitions inside afterSpan) = whole) ->
  InstalledTrace name key world error value nameEq keyEq actor inside ->
  {openingOrdinal : Nat} -> (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole prior) ->
  (0 stamped : locatedActionOrdinal (episodeBegin stamp) = openingOrdinal) ->
  (component : Component key value world error) -> (parent : Parent name) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table (Reloading remaining undo view))) ->
  {endBit : Bool} -> {endTable : OwnedTable key value (componentProvisions component)} ->
  {endUndo, finalUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {endProgram : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (0 endFound : lookupFiber @{nameEq} actor (registry boundary) = Just (MkFiber component parent endBit endTable (Reloading endProgram endUndo view))) ->
  {suffix : List (L3R61Forward whole)} ->
  L3R61CapturedBlock nameEq keyEq actor whole openingOrdinal component terminal boundary endUndo finalUndo suffix ->
  (earlier : List (L3R61Forward whole) **
   consumed : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
    (remaining = consumed ++ endProgram, length earlier = length consumed,
     L3R61CapturedBlock nameEq keyEq actor whole openingOrdinal component terminal cut undo finalUndo (earlier ++ suffix)))
l3r61PrependReloadingSpan _ _ _ _ _ _ (InstalledEnd _) _ _ _ _ _ _ _ _ _ found endFound attached =
  case justInjective (trans (sym found) endFound) of
    Refl => ([] ** [] ** (Refl, Refl, attached))
l3r61PrependReloadingSpan {name} {key} {world} {error} {value}
    nameEq keyEq actor {cut} {boundary} {last} {whole} prior afterSpan split
    (InstalledStep {middle} action tag checked rest source later) {openingOrdinal} stamp stamped
    component parent view bit table undo remaining found {endBit} {endTable} {endUndo} {endProgram} endFound attached =
  case l3r48ClassifyInstalledAction nameEq keyEq actor cut middle action tag checked source (installedTraceStart later) of
    L3R48Foreign distinct =>
      case l3r61AdvanceStamp stamp action tag checked source (installedTraceStart later) of
        (nextStamp ** same) => case l3r61PrependReloadingSpan nameEq keyEq actor
            (appendTransitions prior (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions))
            afterSpan (l3r58AdvanceSplit prior (Fired nameEq keyEq action tag checked) (appendTransitions rest afterSpan) split)
            later nextStamp (trans same stamped) component parent view bit table undo remaining
            (trans (l3r48CheckedForeignLookup nameEq keyEq actor cut middle action tag checked distinct) found) endFound attached of
          (earlier ** consumed ** (program, count, block)) => (earlier ** consumed ** (program, count,
            l3r61PrependCapturedPath (l3r56FramePath nameEq keyEq actor (Fired nameEq keyEq action tag checked) (occurrence action checked split) (Left distinct)) block))
    L3R48Retire =>
      case l3r61AdvanceStamp stamp (ORetire actor) tag checked source (installedTraceStart later) of
        (nextStamp ** same) => case l3r61PrependReloadingSpan nameEq keyEq actor
            (appendTransitions prior (MoreTransitions (Fired nameEq keyEq (ORetire actor) tag checked) NoTransitions))
            afterSpan (l3r58AdvanceSplit prior (Fired nameEq keyEq (ORetire actor) tag checked) (appendTransitions rest afterSpan) split)
            later nextStamp (trans same stamped) component parent view True table undo remaining
            (l3r48CheckedRetireLookup nameEq keyEq actor cut middle tag (MkFiber component parent bit table (Reloading remaining undo view)) found checked)
            endFound attached of
          (earlier ** consumed ** (program, count, block)) => (earlier ** consumed ** (program, count,
            l3r61PrependCapturedPath (l3r56FramePath nameEq keyEq actor (Fired nameEq keyEq (ORetire actor) tag checked) (occurrence (ORetire actor) checked split) (Right Refl)) block))
    L3R48Divert => void (l3r61NoUnloadingBeforeReload nameEq keyEq actor later endReloads
      (l3r48DivertUnloads nameEq keyEq actor cut middle tag checked))
    L3R48Leave => void (nothingIsNotJust (trans (sym (the (applyAction @{nameEq} @{keyEq} (LLeave actor) cut = Nothing)
      (rewrite found in Refl))) (checkedActionProjects nameEq keyEq (LLeave actor) cut middle tag checked)))
    L3R48Advance =>
      case l3r61ReadIterBeforeReload nameEq keyEq actor tag checked later endReloads component parent bit table undo view remaining found of
        (step ** restProgram ** native ** (atHead, _, resumes)) =>
          case l3r61AdvanceStamp stamp (LAdvance actor) tag checked source (installedTraceStart later) of
            (nextStamp ** same) => case l3r61PrependReloadingSpan nameEq keyEq actor
                (appendTransitions prior (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) NoTransitions))
                afterSpan (l3r58AdvanceSplit prior (Fired nameEq keyEq (LAdvance actor) tag checked) (appendTransitions rest afterSpan) split)
                later nextStamp (trans same stamped) component parent view bit (localTable (stageAfter (nativeEvaluation native)))
                (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse (nativeEvaluation native)))
                restProgram resumes endFound attached of
              (earlier ** consumed ** (program, count, block)) =>
                (MkL3R61Forward nameEq keyEq actor component view step restProgram
                  (MkLocatedActionOccurrence cut middle prior (Fired nameEq keyEq (LAdvance actor) tag checked)
                    (appendTransitions rest afterSpan) Refl split) undo
                  (L3R61Matched nameEq keyEq actor (MkLocatedActionOccurrence cut middle prior (Fired nameEq keyEq (LAdvance actor) tag checked)
                    (appendTransitions rest afterSpan) Refl split) component view step restProgram undo native) stamp :: earlier **
                 step :: consumed ** (trans atHead (cong (step ::) program), cong S count,
                  L3R61CapturedStep nameEq keyEq actor whole openingOrdinal component _
                    (MkLocatedActionOccurrence cut middle prior (Fired nameEq keyEq (LAdvance actor) tag checked)
                      (appendTransitions rest afterSpan) Refl split)
                    (L3R61Matched nameEq keyEq actor (MkLocatedActionOccurrence cut middle prior (Fired nameEq keyEq (LAdvance actor) tag checked)
                      (appendTransitions rest afterSpan) Refl split) component view step restProgram undo native) stamp stamped
                    (\notLanding => void (uninhabited notLanding)) L3R56Stay block))
  where
    0 occurrence : (actual : Action name key value world error) ->
      (0 paid : checkedApplyAction @{nameEq} @{keyEq} actual cut = Just (tag, middle)) ->
      (0 extent : appendTransitions prior (MoreTransitions (Fired {before = cut} {afterState = middle} nameEq keyEq actual tag paid)
        (appendTransitions rest afterSpan)) = whole) ->
      OccursIn (Fired {before = cut} {afterState = middle} nameEq keyEq actual tag paid) whole
    occurrence actual paid extent = replace {p = OccursIn (Fired {before = cut} {afterState = middle} nameEq keyEq actual tag paid)} extent
      (l3r51OccursAfterAppend prior (MoreTransitions (Fired nameEq keyEq actual tag paid) (appendTransitions rest afterSpan)) OccursHere)

    0 endReloads : reloadingAt @{nameEq} actor boundary = True
    endReloads = rewrite endFound in Refl
