module DGamma.CP5L3R64CompareProgramRuns

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R58CompareForwardImages
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Run
import DGamma.CP5L3R64ExactHeadRun
import DGamma.CP5L3R64ProgramWord
import DGamma.CP5L3R64ProjectedHeadFrame
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Synchronize two already defined selections on the same literal code.
||| We compare projected ambient and owner bindings at each actual run
||| cut, and frame each run's own foreign bindings throughout.
public export
0 l3r64CompareProgramRuns :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actorL, actorR : name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {component : Component key value world error} ->
  (program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 demand : {head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
    {tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
    program = head :: tail -> dependencies (componentDependencies component) = []) ->
  {wordL : List (L3R61Forward tapeL)} -> {wordR : List (L3R61Forward tapeR)} ->
  L3R64ProgramWord nameEq keyEq actorL component program [] wordL ->
  L3R64ProgramWord nameEq keyEq actorR component program [] wordR ->
  (inL, inR, outL, outR : EffectState name key value world) ->
  L3R61Run tapeL wordL inL outL -> L3R61Run tapeR wordR inR outR ->
  effectAmbient inL = effectAmbient inR ->
  bindings (effectTables inL actorL) = bindings (effectTables inR actorR) ->
  (effectAmbient outL = effectAmbient outR,
   bindings (effectTables outL actorL) = bindings (effectTables outR actorR),
   (watcher : name) -> (0 apart : Not (watcher = actorL)) -> bindings (effectTables outL watcher) = bindings (effectTables inL watcher),
   (watcher : name) -> (0 apart : Not (watcher = actorR)) -> bindings (effectTables outR watcher) = bindings (effectTables inR watcher))
l3r64CompareProgramRuns [] _ (L3R64WordEnd _ _ _ _) (L3R64WordEnd _ _ _ _) _ _ _ _ L3R61Nil L3R61Nil ambient rows =
  (ambient, rows, \_, _ => Refl, \_, _ => Refl)
l3r64CompareProgramRuns {nameEq} {keyEq} {actorL} {actorR} {tapeL} {tapeR} {component}
    (step :: rest) demand
    (L3R64WordHead _ _ _ _ {view = viewL} {undo = undoL} locL nativeL stampL exactL codeL)
    (L3R64WordHead _ _ _ _ {view = viewR} {undo = undoR} locR nativeR stampR exactR codeR)
    inL inR outL outR (L3R61Cons {middle = midL} labelL ranL tailL) (L3R61Cons {middle = midR} labelR ranR tailR)
    ambient rows =
  case l3r58CompareForwardImages leftYield rightYield inL inR midL midR
      (demand {head = step} {tail = rest} Refl) ambient rows leftRan rightRan of
    (newAmbient, newRows) => case l3r64CompareProgramRuns rest (\_ => demand {head = step} {tail = rest} Refl)
        codeL codeR midL midR outL outR tailL tailR newAmbient newRows of
      (finalAmbient, finalRows, foreignL, foreignR) => (finalAmbient, finalRows,
        \watcher, apart => trans (foreignL watcher apart) (l3r64ProjectedHeadFrame leftYield inL midL leftRan watcher apart),
        \watcher, apart => trans (foreignR watcher apart) (l3r64ProjectedHeadFrame rightYield inR midR rightRan watcher apart))
  where
    0 leftYield : L3R48LocatedYield nameEq keyEq actorL tapeL component viewL step rest
    leftYield = MkL3R48LocatedYield locL undoL nativeL

    0 rightYield : L3R48LocatedYield nameEq keyEq actorR tapeR component viewR step rest
    rightYield = MkL3R48LocatedYield locR undoR nativeR

    0 leftRan : runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield leftYield))) inL = Just midL
    leftRan = l3r64ExactHeadRun leftYield stampL labelL exactL ranL

    0 rightRan : runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield rightYield))) inR = Just midR
    rightRan = l3r64ExactHeadRun rightYield stampR labelR exactR ranR
