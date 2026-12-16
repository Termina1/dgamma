module DGamma.CP5L3R57MatchedFirstForward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R56EmptyOriginCapability
import DGamma.CP5L3R56EmptyOriginLocalInput
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57FirstOriginalForward
import DGamma.CP5L3R57LocatedForwardSuccess
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare the two successful isolated first outputs from the one common
||| empty projection, in their respective actor coordinates. Each output
||| keeps a separate path to its own literal physical post-yield cut.
public export
0 l3r57MatchedFirstForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  (position : L3R48ProgramOffset (componentProgram component) Z step rest) ->
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (isolatedL : EffectState name key value world ** isolatedR : EffectState name key value world **
    ( (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator
          (l3r48IteratorStageAtYield (stampedYield (fst (l3r48PairedOriginalYields pair position)))))) (projectEffectState @{nameEq} initial) = Just isolatedL,
       L3R56ForeignPath keyEq actor tapeL isolatedL
         (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence (stampedYield (fst (l3r48PairedOriginalYields pair position))))))),
      (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator
          (l3r48IteratorStageAtYield (stampedYield (snd (l3r48PairedOriginalYields pair position)))))) (projectEffectState @{nameEq} initial) = Just isolatedR,
       L3R56ForeignPath keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) tapeR isolatedR
         (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence (stampedYield (snd (l3r48PairedOriginalYields pair position))))))),
      effectAmbient isolatedL = effectAmbient isolatedR,
      bindings (effectTables isolatedL actor) =
        bindings (effectTables isolatedR (renameForward (currentNameBijection (endpointRenaming inputs)) actor))))
l3r57MatchedFirstForward {name} {key} {world} {error} {value} {nameEq} {keyEq} {initial} {inputs} {actor} {component} {viewL} {step}
    pair position independentL independentR empty alignedL alignedR =
  case l3r57FirstOriginalForward (leftOriginalUndo pair) position empty alignedL independentL of
    (isolatedL ** (ranL, pathL, _)) => case l3r57FirstOriginalForward (rightOriginalUndo pair) position empty alignedR independentR of
      (isolatedR ** (ranR, pathR, _)) =>
        case l3r57LocatedForwardSuccess (stampedYield (fst (l3r48PairedOriginalYields pair position)))
            (projectEffectState @{nameEq} initial) isolatedL ranL of
          (capL ** outL ** _ ** (resolvedL, callbackL, installedL)) =>
            case l3r57LocatedForwardSuccess (stampedYield (snd (l3r48PairedOriginalYields pair position)))
                (projectEffectState @{nameEq} initial) isolatedR ranR of
              (capR ** outR ** _ ** (resolvedR, callbackR, installedR)) =>
                case compareImages isolatedL isolatedR outL outR installedL installedR
                    (compareCallback (justInjective (trans (sym resolvedL) (trans
                      (l3r56EmptyOriginCapability nameEq keyEq viewL (peerUndoView pair) initial empty) resolvedR))) callbackL callbackR) of
                  (ambient, rows) => (isolatedL ** isolatedR ** ((ranL, pathL), (ranR, pathR), ambient, rows))
  where
    0 compareCallback :
      {capL, capR : DepValues key value (dependencies (componentDependencies component))} ->
      {outL, outR : LocalState key value world (componentProvisions component)} ->
      {undoLeft, undoRight : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      capL = capR ->
      runStepEffect step capL (l3r50AnchorLocalInput keyEq (componentProvisions component) actor (projectEffectState @{nameEq} initial)) = Right (outL, undoLeft) ->
      runStepEffect step capR (l3r50AnchorLocalInput keyEq (componentProvisions component)
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (projectEffectState @{nameEq} initial)) = Right (outR, undoRight) ->
      outL = outR
    compareCallback {capL} Refl callbackL callbackR =
      case trans (sym callbackL) (trans (cong (runStepEffect step capL)
          (l3r56EmptyOriginLocalInput nameEq keyEq (componentProvisions component) actor
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor) initial empty)) callbackR) of
        Refl => Refl

    0 installedObservations : (own : name) -> (output : LocalState key value world (componentProvisions component)) ->
      (image : EffectState name key value world) ->
      setEffectTable @{nameEq} own (ownedValues (localTable output))
        (setEffectAmbient (localWorld output) (projectEffectState @{nameEq} initial)) = image ->
      (effectAmbient image = localWorld output, bindings (effectTables image own) = bindings (ownedValues (localTable output)))
    installedObservations own output image installed = inspect (decEq @{nameEq} own own) Refl
      where
        0 inspect : (seen : Dec (own = own)) -> decEq @{nameEq} own own = seen ->
          (effectAmbient image = localWorld output, bindings (effectTables image own) = bindings (ownedValues (localTable output)))
        inspect (Yes Refl) observed = rewrite sym installed in (Refl, rewrite observed in Refl)
        inspect (No different) _ = void (different Refl)

    0 compareImages : (isolatedL, isolatedR : EffectState name key value world) ->
      (outL, outR : LocalState key value world (componentProvisions component)) ->
      setEffectTable @{nameEq} actor (ownedValues (localTable outL))
        (setEffectAmbient (localWorld outL) (projectEffectState @{nameEq} initial)) = isolatedL ->
      setEffectTable @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (ownedValues (localTable outR))
        (setEffectAmbient (localWorld outR) (projectEffectState @{nameEq} initial)) = isolatedR ->
      outL = outR ->
      (effectAmbient isolatedL = effectAmbient isolatedR, bindings (effectTables isolatedL actor) =
        bindings (effectTables isolatedR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)))
    compareImages isolatedL isolatedR outL _ installedL installedR Refl =
      case installedObservations actor outL isolatedL installedL of
        (worldL, rowsL) => case installedObservations (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            outL isolatedR installedR of
          (worldR, rowsR) => (trans worldL (sym worldR), trans rowsL (sym rowsR))
