module DGamma.CP5L3R60PushForeign

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5L3R60ExchangeForward
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R60Run
import DGamma.CP5L3R60RunTransport
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Move one foreign head beyond an unchanged selected subword. Recurse on
||| the strict owner spine because the tail run itself is freshly transported.
public export
0 l3r60PushForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> TraceIndependent name key world error value keyEq whole ->
  (actor : name) -> (label : L3R60Forward whole) -> (0 apart : Not (forwardActor label = actor)) ->
  {selected : List (L3R60Forward whole)} ->
  (0 owners : All (\entry => forwardActor entry = actor) selected) ->
  {source, middle, target : EffectState name key value world} ->
  (0 ran : runTraceEffectTransformation (l3r60ForwardTransformation label) source = Just middle) ->
  L3R60Run whole selected middle target ->
  (cut : EffectState name key value world ** finalImage : EffectState name key value world **
    (L3R60Run whole selected source cut,
     runTraceEffectTransformation (l3r60ForwardTransformation label) cut = Just finalImage,
     EffectStateRelated keyEq finalImage target))
l3r60PushForeign keyEq independent actor label apart [] {source} {middle} ran L3R60Nil =
  (source ** middle ** (L3R60Nil, ran, reflexive (EffectStateEquivalence keyEq) middle))
l3r60PushForeign keyEq independent actor label apart (own :: owners) {source} {middle} ran
    (L3R60Cons {middle = targetHead} head ranHead tail) =
  case l3r60ExchangeForward independent label (l3r60ForwardTransformation head)
         (\same => apart (trans same own)) source middle targetHead ran ranHead of
    (firstImage ** swapped ** (ownRan, foreignRan, related)) =>
      case l3r60RunTransport keyEq related tail of
        (transported ** (movedTail, transportedFrame)) =>
          case l3r60PushForeign keyEq independent actor label apart owners foreignRan movedTail of
            (newCut ** finalImage ** (groupedTail, pushed, finalFrame)) =>
              (newCut ** finalImage ** (L3R60Cons head ownRan groupedTail, pushed,
                transitive (EffectStateEquivalence keyEq) finalFrame transportedFrame))
