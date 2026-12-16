module DGamma.CP5L3R58CompareForwardImages

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R57LocatedForwardSuccess
import DGamma.CP5L3R58EmptyCapabilityAgreement
import DGamma.CP5L3R58InstalledImageReads
import DGamma.CP5L3R58IsolatedInput
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare two defined forward applications of the same literal stage in
||| the respective original actor frames, at arbitrary isolated sources.
public export
0 l3r58CompareForwardImages :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actorL, actorR : name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {component : Component key value world error} ->
  {viewL, viewR : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yieldL : L3R48LocatedYield nameEq keyEq actorL tapeL component viewL step rest) ->
  (yieldR : L3R48LocatedYield nameEq keyEq actorR tapeR component viewR step rest) ->
  (left, right, imageL, imageR : EffectState name key value world) ->
  dependencies (componentDependencies component) = [] ->
  effectAmbient left = effectAmbient right ->
  bindings (effectTables left actorL) = bindings (effectTables right actorR) ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yieldL))) left = Just imageL ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yieldR))) right = Just imageR ->
  (effectAmbient imageL = effectAmbient imageR, bindings (effectTables imageL actorL) = bindings (effectTables imageR actorR))
l3r58CompareForwardImages {key} {world} {error} {value} {nameEq} {keyEq} {actorL} {actorR} {component} {viewL} {viewR} {step}
    yieldL yieldR left right imageL imageR empty ambient rows ranL ranR =
  case l3r57LocatedForwardSuccess yieldL left imageL ranL of
    (capL ** outL ** _ ** (resolvedL, callbackL, installedL)) =>
      case l3r57LocatedForwardSuccess yieldR right imageR ranR of
        (capR ** outR ** _ ** (resolvedR, callbackR, installedR)) =>
          case l3r58InstalledImageReads nameEq actorL outL left imageL installedL of
            (ambientL, ownL) => case l3r58InstalledImageReads nameEq actorR outR right imageR installedR of
              (ambientR, ownR) => compareReads {outputL = outL} {outputR = outR} ambientL ownL ambientR ownR
                (justInjective (cong readOutput (trans (sym callbackL) (trans (cong (runStepEffect step capL)
                  (l3r58IsolatedInput keyEq (componentProvisions component) actorL actorR left right ambient rows))
                  (trans (cong (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) actorR right))
                    (justInjective (trans (sym resolvedL) (trans (l3r58EmptyCapabilityAgreement keyEq viewL viewR left right empty) resolvedR))))
                    callbackR)))))
  where
    0 readOutput : Either error (LocalState key value world (componentProvisions component),
      LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      Maybe (LocalState key value world (componentProvisions component))
    readOutput (Left _) = Nothing
    readOutput (Right (output, _)) = Just output

    0 compareReads : {outputL, outputR : LocalState key value world (componentProvisions component)} ->
      effectAmbient imageL = localWorld outputL ->
      bindings (effectTables imageL actorL) = bindings (ownedValues (localTable outputL)) ->
      effectAmbient imageR = localWorld outputR ->
      bindings (effectTables imageR actorR) = bindings (ownedValues (localTable outputR)) ->
      outputL = outputR ->
      (effectAmbient imageL = effectAmbient imageR, bindings (effectTables imageL actorL) = bindings (effectTables imageR actorR))
    compareReads ambientL ownL ambientR ownR Refl = (trans ambientL (sym ambientR), trans ownL (sym ownR))
