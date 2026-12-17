module DGamma.CP5L3R58FoldOriginalSpines

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R49EmptySpineUndo
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R58EndSpineOwn
import DGamma.CP5L3R58MatchedForward
import DGamma.CP5L3R58PushMatchedInverses
import DGamma.CP5L3R58ReadNextSpine
import DGamma.CP5L3R58ReadyLocated
import DGamma.CP5L3R58SpineReady
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Recursion on the common remaining literal program, independently
||| reading the physical Frames and Yield of each R48 spine. Continue
||| from the very two isolated forward images with their physical paths.
public export
0 l3r58FoldOriginalSpines :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actorL, actorR : name} ->
  {component : Component key value world error} -> {viewL, viewR : View name (dependencies (componentDependencies component))} ->
  {firstL, cursorL, endL, firstR, cursorR, endR : SystemState name key value world error} ->
  {wholeL : Transitions firstL endL} -> {wholeR : Transitions firstR endR} ->
  {tapeL : Transitions cursorL endL} -> {tapeR : Transitions cursorR endR} ->
  {startL, startR, undoL, undoR : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  ({head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
    {tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
    program = head :: tail -> dependencies (componentDependencies component) = []) ->
  TraceIndependent name key world error value keyEq wholeL -> TraceIndependent name key world error value keyEq wholeR ->
  (priorL : Transitions firstL cursorL) -> (0 splitL : appendTransitions priorL tapeL = wholeL) ->
  (priorR : Transitions firstR cursorR) -> (0 splitR : appendTransitions priorR tapeR = wholeR) ->
  (left : L3R48UndoSpine nameEq keyEq actorL component viewL tapeL program startL undoL) ->
  (right : L3R48UndoSpine nameEq keyEq actorR component viewR tapeR program startR undoR) ->
  (isolatedL, isolatedR : EffectState name key value world) ->
  L3R56ForeignPath keyEq actorL wholeL isolatedL (projectEffectState @{nameEq} cursorL) ->
  L3R56ForeignPath keyEq actorR wholeR isolatedR (projectEffectState @{nameEq} cursorR) ->
  effectAmbient isolatedL = effectAmbient isolatedR ->
  bindings (effectTables isolatedL actorL) = bindings (effectTables isolatedR actorR) ->
  AccumulatorRelated startL startR ->
  (AccumulatorRelated undoL undoR,
   bindings (effectTables (projectEffectState @{nameEq} endL) actorL) =
   bindings (effectTables (projectEffectState @{nameEq} endR) actorR))
l3r58FoldOriginalSpines [] _ _ _ priorL splitL priorR splitR left right _ _ pathL pathR _ rows older =
  ((\input => rewrite sym (l3r49EmptySpineUndo left) in rewrite sym (l3r49EmptySpineUndo right) in older input),
   trans (sym (l3r58EndSpineOwn priorL splitL left pathL)) (trans rows (l3r58EndSpineOwn priorR splitR right pathR)))
l3r58FoldOriginalSpines (step :: rest) demand indL indR priorL splitL priorR splitR left right isolatedL isolatedR pathL pathR ambient rows older =
  case l3r58ReadNextSpine priorL splitL left pathL of
    MkL3R58SpineReady bL aL pL eL tL sL nL tailL reachedL =>
      case l3r58ReadNextSpine priorR splitR right pathR of
        MkL3R58SpineReady bR aR pR eR tR sR nR tailR reachedR =>
          case l3r58MatchedForward
            (l3r58ReadyLocated (MkL3R58SpineReady bL aL pL eL tL sL nL tailL reachedL))
            (l3r58ReadyLocated (MkL3R58SpineReady bR aR pR eR tR sR nR tailR reachedR))
            indL indR isolatedL isolatedR reachedL reachedR (demand {head = step} {tail = rest} Refl) ambient rows of
            (imageL ** imageR ** ((_, afterL), (_, afterR), newAmbient, newRows)) =>
              l3r58FoldOriginalSpines rest (\_ => demand {head = step} {tail = rest} Refl) indL indR
                (appendTransitions pL (MoreTransitions eL NoTransitions)) (l3r58AdvanceSplit pL eL tL sL)
                (appendTransitions pR (MoreTransitions eR NoTransitions)) (l3r58AdvanceSplit pR eR tR sR)
                tailL tailR imageL imageR afterL afterR newAmbient newRows
                (l3r58PushMatchedInverses
                  (l3r58ReadyLocated (MkL3R58SpineReady bL aL pL eL tL sL nL tailL reachedL))
                  (l3r58ReadyLocated (MkL3R58SpineReady bR aR pR eR tR sR nR tailR reachedR))
                  indL indR isolatedL isolatedR reachedL reachedR (demand {head = step} {tail = rest} Refl) ambient rows older)
