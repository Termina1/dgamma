module DGamma.CP5L3R51StampedPrefixReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OpeningGenerationAtCut
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R48YieldAtOffset
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The stamped yield has the same physical origin and the exact opening
||| extension of the suffix offset's prefix. Pair the cut with its indexed
||| tape so transporting this observation cannot drop the cut identity.
public export
0 l3r51StampedPrefixReadback :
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
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  the (cut : SystemState name key value world error ** Transitions initial cut)
    (actionBeforeState (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position))) **
     beforeActionOccurrence (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))) =
    (actionBeforeState (atYieldOccurrence (l3r48YieldAtOffset (originalUndoSpine body) position)) **
     appendTransitions (traceBeforeLastOpening (nativeOpening body))
       (MoreTransitions (beginTransition (lastOpeningStep (nativeOpening body)))
         (beforeActionOccurrence (atYieldOccurrence (l3r48YieldAtOffset (originalUndoSpine body) position)))))
l3r51StampedPrefixReadback {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {initial} {component} {view} {step} {rest} body position =
  seeLocated (l3r48YieldAtOffset (originalUndoSpine body) position) Refl
  where
    0 seeLocated :
      (observed : L3R48LocatedYield nameEq keyEq actor (traceAfterLastOpening (nativeOpening body)) component view step rest) ->
      l3r48YieldAtOffset (originalUndoSpine body) position = observed ->
      the (cut : SystemState name key value world error ** Transitions initial cut)
        (actionBeforeState (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position))) **
         beforeActionOccurrence (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))) =
        (actionBeforeState (atYieldOccurrence observed) ** appendTransitions (traceBeforeLastOpening (nativeOpening body))
          (MoreTransitions (beginTransition (lastOpeningStep (nativeOpening body))) (beforeActionOccurrence (atYieldOccurrence observed))))
    seeLocated (MkL3R48LocatedYield (MkLocatedActionOccurrence before _ prior edge later actionExact split) accum native) readLocated =
      seeCut (l3r48OpeningGenerationAtCut (originalUndoGeneration body) prior (MoreTransitions edge later) split) Refl
      where
        0 seeCut : (observedCut : (site : Nat ** live : GenerationEnvironment name **
          ( GenerationTraceScan nameEq (S (openingSite (originalUndoGeneration body))) (openingLive (originalUndoGeneration body)) prior site live,
            GenerationTraceScan nameEq site live (MoreTransitions edge later) (originalScanEndSite body) (originalScanEndLive body),
            lookupCurrentGeneration @{nameEq} actor live = Just (openingStamp (originalUndoGeneration body)) ))) ->
          l3r48OpeningGenerationAtCut (originalUndoGeneration body) prior (MoreTransitions edge later) split = observedCut ->
          the (cut : SystemState name key value world error ** Transitions initial cut)
            (actionBeforeState (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position))) **
             beforeActionOccurrence (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))) =
            (before ** appendTransitions (traceBeforeLastOpening (nativeOpening body))
              (MoreTransitions (beginTransition (lastOpeningStep (nativeOpening body))) prior))
        seeCut (_ ** _ ** (_, _, _)) cutExact = rewrite readLocated in rewrite cutExact in Refl
