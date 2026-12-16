module DGamma.CP5L3R60ExchangeForward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.Metatheory
import DGamma.Unified
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exchange one retained letter followed by a different actor's generated
||| map (in particular its retained forward or its actual Unload). Consume
||| Eq. 54 commutation at the given defined input with two observed readbacks.
public export
0 l3r60ExchangeForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {keyEq : DecEq key} -> {actor : name} ->
  TraceIndependent name key world error value keyEq whole ->
  (label : L3R60Forward whole) ->
  (other : TraceEffectTransformation name key world error value actor whole) ->
  (0 apart : Not (forwardActor label = actor)) ->
  (source, middle, target : EffectState name key value world) ->
  (0 ranForward : runTraceEffectTransformation (l3r60ForwardTransformation label) source = Just middle) ->
  (0 ranOther : runTraceEffectTransformation other middle = Just target) ->
  (firstImage : EffectState name key value world ** finalImage : EffectState name key value world **
    (runTraceEffectTransformation other source = Just firstImage,
     runTraceEffectTransformation (l3r60ForwardTransformation label) firstImage = Just finalImage,
     EffectStateRelated keyEq finalImage target))
l3r60ExchangeForward {name} {key} {world} {value} {keyEq} {actor}
    independent label other apart source middle target ranForward ranOther =
  observeFirst (runTraceEffectTransformation other source) Refl
  where
    0 original : partialCompose (runTraceEffectTransformation other)
      (runTraceEffectTransformation (l3r60ForwardTransformation label)) source = Just target
    original = rewrite ranForward in ranOther

    0 observed : (seen : Maybe (EffectState name key value world)) ->
      partialCompose (runTraceEffectTransformation (l3r60ForwardTransformation label))
        (runTraceEffectTransformation other) source = seen ->
      PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) seen (Just target)
    observed seen read =
      replace {p = \right => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) seen right}
        original (replace {p = \left => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
          left (partialCompose (runTraceEffectTransformation other)
            (runTraceEffectTransformation (l3r60ForwardTransformation label)) source)}
          read (generatedMonoidsCommute independent (forwardActor label) actor apart
            (l3r60ForwardTransformation label) other source))

    0 noUndefined : PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) Nothing (Just target) -> Void
    noUndefined PartialUndefined impossible
    noUndefined (PartialDefined _) impossible

    0 observeSecond : (firstImage : EffectState name key value world) ->
      runTraceEffectTransformation other source = Just firstImage ->
      (seen : Maybe (EffectState name key value world)) ->
      runTraceEffectTransformation (l3r60ForwardTransformation label) firstImage = seen ->
      (finalImage : EffectState name key value world **
        (runTraceEffectTransformation (l3r60ForwardTransformation label) firstImage = Just finalImage,
         EffectStateRelated keyEq finalImage target))
    observeSecond image firstRead Nothing secondRead =
      void (noUndefined (observed Nothing (rewrite firstRead in secondRead)))
    observeSecond image firstRead (Just corner) secondRead =
      case observed (Just corner) (rewrite firstRead in secondRead) of
        PartialDefined related => (corner ** (secondRead, related))

    0 observeFirst : (seen : Maybe (EffectState name key value world)) ->
      runTraceEffectTransformation other source = seen ->
      (firstImage : EffectState name key value world ** finalImage : EffectState name key value world **
        (runTraceEffectTransformation other source = Just firstImage,
         runTraceEffectTransformation (l3r60ForwardTransformation label) firstImage = Just finalImage,
         EffectStateRelated keyEq finalImage target))
    observeFirst Nothing read = void (noUndefined (observed Nothing (rewrite read in Refl)))
    observeFirst (Just image) read =
      case observeSecond image read (runTraceEffectTransformation (l3r60ForwardTransformation label) image) Refl of
        (corner ** (ran, frame)) => (image ** corner ** (read, ran, frame))
