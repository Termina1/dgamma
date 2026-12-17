module DGamma.CP5L3R57ExchangePath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangeActual
import DGamma.CP5L3R57IteratorForwardRelated
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Move a defined selected iterator backwards across a same-original
||| foreign path. Every exchanged hop keeps its occurrence but is applied
||| at its new input; none are claimed to be new checked LTS steps.
public export
0 l3r57ExchangePath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} -> {actor : name} ->
  (keyEq : DecEq key) -> (stage : IteratorStage name key world error value actor whole) ->
  TraceIndependent name key world error value keyEq whole ->
  {source, target, targetAfter : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole source target ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) target = Just targetAfter ->
  (sourceAfter : EffectState name key value world **
    (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source = Just sourceAfter,
     L3R56ForeignPath keyEq actor whole sourceAfter targetAfter))
l3r57ExchangePath keyEq stage independent {targetAfter} L3R56Stay ran =
  (targetAfter ** (ran, L3R56Stay))
l3r57ExchangePath {name} {key} {world} {value} keyEq stage independent {source}
    (L3R56Bridge {middle} related tail) ran =
  case l3r57ExchangePath keyEq stage independent tail ran of
    (middleAfter ** (middleRan, shiftedTail)) =>
      case l3r51DefinedAgainstJust
          (replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
            (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source) seen}
            middleRan (l3r57IteratorForwardRelated keyEq stage source middle related)) of
        (sourceAfter ** (sourceRan, framed)) => (sourceAfter ** (sourceRan, L3R56Bridge framed shiftedTail))
l3r57ExchangePath keyEq stage independent {source}
    (L3R56Actual {middle} before afterState edgeNameEq edgeKeyEq action tag checked occurs foreignActor originalRun tail) ran =
  case l3r57ExchangePath keyEq stage independent tail ran of
    (middleAfter ** (middleRan, shiftedTail)) =>
      case l3r57ExchangeActual stage independent before afterState edgeNameEq edgeKeyEq action tag checked occurs
          foreignActor source middle middleAfter originalRun middleRan of
        (sourceAfter ** corner ** (sourceRan, foreignRan, framed)) =>
          (sourceAfter ** (sourceRan, L3R56Actual before afterState edgeNameEq edgeKeyEq action tag checked occurs
            foreignActor foreignRan (L3R56Bridge framed shiftedTail)))
