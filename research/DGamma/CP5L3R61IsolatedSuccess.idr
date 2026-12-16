module DGamma.CP5L3R61IsolatedSuccess

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ForwardFromYield
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61IsolatedOutcome
import DGamma.CP5L3R61OutcomeData
import DGamma.CP5L3R61Stage
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Native success and Eq. 55 force an actual isolated Right, not a
||| manufactured callback result. Read the evaluator at this very input.
public export
0 l3r61IsolatedSuccess :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> TraceIndependent name key world error value (forwardKeyEq label) whole ->
  (input, image : EffectState name key value world) ->
  L3R56ForeignPath (forwardKeyEq label) (forwardActor label) whole input
    (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) ->
  runTraceEffectTransformation (l3r61ForwardTransformation label) input = Just image ->
  (capability : DepValues key value (dependencies (componentDependencies (forwardComponent label))) **
   next : LocalState key value world (componentProvisions (forwardComponent label)) **
   undo : (LocalState key value world (componentProvisions (forwardComponent label)) -> LocalState key value world (componentProvisions (forwardComponent label))) **
    (resolveEffectValues @{forwardKeyEq label} (dependencies (componentDependencies (forwardComponent label))) (forwardView label) input = Just capability,
     runStepEffect (forwardStep label) capability
       (l3r50AnchorLocalInput (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label) input) = Right (next, undo),
     setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input) = image))
l3r61IsolatedSuccess {name} {key} {world} {error} {value}
    label independent input image path ran = observeResolution
      (resolveEffectValues @{forwardKeyEq label} (dependencies (componentDependencies (forwardComponent label))) (forwardView label) input) Refl
  where
    0 compareOutcome : (seen : Maybe (IteratorStageOutcome name key value world error)) ->
      iteratorStageOutcomeComponentData (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
        (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) input = seen ->
      IteratorOutcomeAgreement name key value world error (forwardKeyEq label) seen
        (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label)
          (forwardRest label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
          (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label)))))
    compareOutcome seen read = replace {p = \observed => IteratorOutcomeAgreement name key value world error (forwardKeyEq label) observed
      (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label)
        (forwardRest label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
        (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label)))))} read (l3r61IsolatedOutcome label independent input path)

    0 rejectMissing : IteratorOutcomeAgreement name key value world error (forwardKeyEq label) Nothing
      (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label)
        (forwardRest label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
        (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label))))) -> Void
    rejectMissing _ impossible

    0 rejectRaised : (failure : error) -> IteratorOutcomeAgreement name key value world error (forwardKeyEq label) (Just (IteratorRaised failure))
      (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label)
        (forwardRest label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
        (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label))))) -> Void
    rejectRaised _ _ impossible

    0 observeCallback : (capability : DepValues key value (dependencies (componentDependencies (forwardComponent label)))) ->
      resolveEffectValues @{forwardKeyEq label} (dependencies (componentDependencies (forwardComponent label))) (forwardView label) input = Just capability ->
      (seen : Either error (LocalState key value world (componentProvisions (forwardComponent label)),
        LocalState key value world (componentProvisions (forwardComponent label)) -> LocalState key value world (componentProvisions (forwardComponent label)))) ->
      runStepEffect (forwardStep label) capability
        (l3r50AnchorLocalInput (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label) input) = seen ->
      (next : LocalState key value world (componentProvisions (forwardComponent label)) **
       undo : (LocalState key value world (componentProvisions (forwardComponent label)) -> LocalState key value world (componentProvisions (forwardComponent label))) **
        (runStepEffect (forwardStep label) capability
           (l3r50AnchorLocalInput (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label) input) = Right (next, undo),
         setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input) = image))
    observeCallback capability resolved (Left failure) callbackRead =
      void (rejectRaised failure (compareOutcome (Just (IteratorRaised failure)) (rewrite resolved in rewrite callbackRead in Refl)))
    observeCallback capability resolved (Right (next, undo)) callbackRead =
      (next ** undo ** (callbackRead, justInjective (trans (sym observedInstall) ran)))
      where
        0 observedInstall : runTraceEffectTransformation (l3r61ForwardTransformation label) input =
          Just (setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input))
        observedInstall = l3r57ForwardFromYield (l3r61Stage label)
          (trans (l3r61OutcomeData label input) (rewrite resolved in rewrite callbackRead in Refl))

    0 observeResolution : (seen : Maybe (DepValues key value (dependencies (componentDependencies (forwardComponent label))))) ->
      resolveEffectValues @{forwardKeyEq label} (dependencies (componentDependencies (forwardComponent label))) (forwardView label) input = seen ->
      (capability : DepValues key value (dependencies (componentDependencies (forwardComponent label))) **
       next : LocalState key value world (componentProvisions (forwardComponent label)) **
       undo : (LocalState key value world (componentProvisions (forwardComponent label)) -> LocalState key value world (componentProvisions (forwardComponent label))) **
        (resolveEffectValues @{forwardKeyEq label} (dependencies (componentDependencies (forwardComponent label))) (forwardView label) input = Just capability,
         runStepEffect (forwardStep label) capability
           (l3r50AnchorLocalInput (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label) input) = Right (next, undo),
         setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input) = image))
    observeResolution Nothing resolved = void (rejectMissing (compareOutcome Nothing (rewrite resolved in Refl)))
    observeResolution (Just capability) resolved =
      case observeCallback capability resolved (runStepEffect (forwardStep label) capability
        (l3r50AnchorLocalInput (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label) input)) Refl of
        (next ** undo ** (callbackRead, installed)) => (capability ** next ** undo ** (resolved, callbackRead, installed))
