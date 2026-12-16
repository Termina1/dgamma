module DGamma.CP5L3R60FoldCapturedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangeAtYield
import DGamma.CP5L3R60CapturedBlock
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R60NativePushRecovery
import DGamma.CP5L3R60Run
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the defined isolated run by exchanging each actual captured stage
||| over its own foreign path. Thread the fixed native accumulator recovery
||| at those images, and keep the path to the physical terminal cut.
public export
0 l3r60FoldCapturedBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, cut, terminal : SystemState name key value world error} -> {whole : Transitions first last} ->
  {openingOrdinal : Nat} -> {component : Component key value world error} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {letters : List (L3R60Forward whole)} ->
  TraceIndependent name key world error value keyEq whole ->
  L3R60CapturedBlock nameEq keyEq actor whole openingOrdinal component terminal cut startUndo endUndo letters ->
  (isolated : EffectState name key value world) -> {recovered : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} cut) ->
  (0 startRan : accumulatorRuntimeEffectMap nameEq keyEq actor startUndo isolated = Just recovered) ->
  (image : EffectState name key value world ** restored : EffectState name key value world **
    (L3R60Run whole letters isolated image,
     L3R56ForeignPath keyEq actor whole image (projectEffectState @{nameEq} terminal),
     accumulatorRuntimeEffectMap nameEq keyEq actor endUndo image = Just restored,
     EffectStateRelated keyEq restored recovered))
l3r60FoldCapturedBlock {keyEq} independent (L3R60CapturedDone _ _ _ _ _ _ _ tail) isolated {recovered} prior startRan =
  (isolated ** recovered ** (L3R60Nil, l3r56ComposePath prior tail, startRan, reflexive (EffectStateEquivalence keyEq) recovered))
l3r60FoldCapturedBlock {name} {key} {world} {value} {nameEq} {keyEq} {actor} {component}
    independent (L3R60CapturedStep _ _ _ _ _ _ _ yielded stamp _ span restBlock) isolated prior startRan =
  case l3r57ExchangeAtYield yielded independent (l3r56ComposePath prior span) of
    (next ** (ran, reached)) =>
      case l3r51DefinedAgainstJust (replace {p = \seen => PartialRelated (EffectState name key value world)
        (EffectStateRelated keyEq) (accumulatorRuntimeEffectMap nameEq keyEq actor
          (pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yielded)
            (stageInverse (nativeEvaluation (atYieldNative yielded)))) next) seen} startRan
        (l3r60NativePushRecovery yielded independent isolated next (l3r56ComposePath prior span) ran)) of
        (nextRecovered ** (recoverNext, nextFrame)) =>
          case l3r60FoldCapturedBlock independent restBlock next reached recoverNext of
            (image ** restored ** (word, finalPath, finalRan, finalFrame)) =>
              (image ** restored ** (L3R60Cons (MkL3R60Forward nameEq keyEq actor component _ _ _ yielded stamp) ran word,
                finalPath, finalRan, transitive (EffectStateEquivalence keyEq) finalFrame nextFrame))
