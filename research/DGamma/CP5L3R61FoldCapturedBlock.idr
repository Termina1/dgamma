module DGamma.CP5L3R61FoldCapturedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61ExchangeAtCapture
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61NativePushRecovery
import DGamma.CP5L3R61Run
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the defined isolated run by exchanging each actual captured stage
||| over its own foreign path. Thread the fixed native accumulator recovery
||| at those images, and keep the path to the physical terminal cut.
public export
0 l3r61FoldCapturedBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, cut, terminal : SystemState name key value world error} -> {whole : Transitions first last} ->
  {openingOrdinal : Nat} -> {component : Component key value world error} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {letters : List (L3R61Forward whole)} ->
  TraceIndependent name key world error value keyEq whole ->
  L3R61CapturedBlock nameEq keyEq actor whole openingOrdinal component terminal cut startUndo endUndo letters ->
  (isolated : EffectState name key value world) -> {recovered : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} cut) ->
  (0 startRan : accumulatorRuntimeEffectMap nameEq keyEq actor startUndo isolated = Just recovered) ->
  (image : EffectState name key value world ** restored : EffectState name key value world **
    (L3R61Run whole letters isolated image,
     L3R56ForeignPath keyEq actor whole image (projectEffectState @{nameEq} terminal),
     accumulatorRuntimeEffectMap nameEq keyEq actor endUndo image = Just restored,
     EffectStateRelated keyEq restored recovered))
l3r61FoldCapturedBlock {keyEq} independent (L3R61CapturedDone _ _ _ _ _ _ _ tail) isolated {recovered} prior startRan =
  (isolated ** recovered ** (L3R61Nil, l3r56ComposePath prior tail, startRan, reflexive (EffectStateEquivalence keyEq) recovered))
l3r61FoldCapturedBlock {name} {key} {world} {value} {nameEq} {keyEq} {actor} {component}
    independent (L3R61CapturedStep _ _ _ _ _ _ _ {view} {step} {rest} {priorUndo} located native stamp _ _ span restBlock) isolated prior startRan =
  case l3r61ExchangeAtCapture (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp)
      independent (l3r56ComposePath prior span) of
    (next ** (ran, reached)) =>
      case l3r51DefinedAgainstJust (replace {p = \seen => PartialRelated (EffectState name key value world)
        (EffectStateRelated keyEq) (accumulatorRuntimeEffectMap nameEq keyEq actor
          (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo
            (snd (l3r61Evaluated (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp)))) next) seen} startRan
        (l3r61NativePushRecovery (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp)
          independent isolated next (l3r56ComposePath prior span) ran)) of
        (nextRecovered ** (recoverNext, nextFrame)) =>
          case l3r61FoldCapturedBlock independent restBlock next reached recoverNext of
            (image ** restored ** (word, finalPath, finalRan, finalFrame)) =>
              (image ** restored ** (L3R61Cons (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp) ran word,
                finalPath, finalRan, transitive (EffectStateEquivalence keyEq) finalFrame nextFrame))
