module DGamma.CP5L3R48OriginalYieldAtOffset

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R36JoinGenerationScan
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OpeningGenerationAtCut
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R48YieldAtOffset
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an offset's physical yield out of the suffix and back onto the
||| original tape, retaining its exact source stamp from the original scan.
public export
0 l3r48OriginalYieldAtOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  L3R48ProgramOffset (componentProgram component) offset step rest ->
  L3R48StampedYield nameEq keyEq actor tape component view step rest (openingStamp (originalUndoGeneration body))
l3r48OriginalYieldAtOffset {nameEq} {keyEq} {actor} {component} {view} {step} {rest} body position =
  lift (nativeOpening body) (originalUndoGeneration body) (l3r48YieldAtOffset (originalUndoSpine body) position)
  where
    0 lift : (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
      (stamp : L3R48OpeningGeneration nameEq keyEq actor opening (originalScanEndSite body) (originalScanEndLive body)) ->
      L3R48LocatedYield nameEq keyEq actor (traceAfterLastOpening opening) component view step rest ->
      L3R48StampedYield nameEq keyEq actor tape component view step rest (openingStamp stamp)
    lift opening stamp (MkL3R48LocatedYield (MkLocatedActionOccurrence before afterState prior edge later actionEq split) accum native) =
      case l3r48OpeningGenerationAtCut stamp prior (MoreTransitions edge later) split of
        (site ** live ** (atOrigin, _, current)) =>
          MkL3R48StampedYield
            (MkL3R48LocatedYield
              (MkLocatedActionOccurrence before afterState
                (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) prior))
                edge later actionEq
                (trans (appendTransitionsAssociative (traceBeforeLastOpening opening)
                    (MoreTransitions (beginTransition (lastOpeningStep opening)) prior) (MoreTransitions edge later))
                  (trans (cong (appendTransitions (traceBeforeLastOpening opening))
                    (cong (MoreTransitions (beginTransition (lastOpeningStep opening))) split)) (openingSplit opening)))) accum native)
            site live
            (l3r36JoinGenerationScan (openingPriorScan stamp)
              (GenerationTraceScanStep (beginTransition (lastOpeningStep opening)) prior atOrigin)) current
