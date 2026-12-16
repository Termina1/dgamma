module DGamma.CP5L3R57ExchangeActual

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| Exchange a selected iterator with one specified actual foreign
||| occurrence. The fresh runs are not identified with a physical edge.
public export
0 l3r57ExchangeActual :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} -> {actor : name} ->
  (stage : IteratorStage name key world error value actor whole) ->
  TraceIndependent name key world error value keyEq whole ->
  (before, afterState : SystemState name key value world error) ->
  (edgeNameEq : DecEq name) -> (edgeKeyEq : DecEq key) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{edgeNameEq} @{edgeKeyEq} action before = Just (tag, afterState)) ->
  (0 occurs : OccursIn (Fired {before} {afterState} edgeNameEq edgeKeyEq action tag checked) whole) ->
  (0 foreignActor : Not (actor = actionOwner action)) ->
  (source, afterForeign, originalCorner : EffectState name key value world) ->
  partialEffectMapFor edgeNameEq edgeKeyEq action tag before source = Just afterForeign ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) afterForeign = Just originalCorner ->
  (afterOwn : EffectState name key value world ** exchangedCorner : EffectState name key value world **
    (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source = Just afterOwn,
     partialEffectMapFor edgeNameEq edgeKeyEq action tag before afterOwn = Just exchangedCorner,
     EffectStateRelated keyEq exchangedCorner originalCorner))
l3r57ExchangeActual {name} {key} {world} {error} {value} {keyEq} stage independent
    before afterState edgeNameEq edgeKeyEq action tag checked occurs foreignActor source afterForeign originalCorner ranForeign ranOwn =
  observeOwn (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source) Refl
  where
    0 actualAt : (point : EffectState name key value world) ->
      runTraceEffectTransformation (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl)) point =
      partialEffectMapFor edgeNameEq edgeKeyEq action tag before point
    actualAt point = Refl

    0 forwardRuns : partialCompose (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)))
      (runTraceEffectTransformation (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl))) source = Just originalCorner
    forwardRuns = rewrite trans (actualAt source) ranForeign in ranOwn

    0 relatedAt : (seen : Maybe (EffectState name key value world)) ->
      partialCompose (runTraceEffectTransformation (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl)))
        (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage))) source = seen ->
      PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) seen (Just originalCorner)
    relatedAt seen exact =
      replace {p = \right => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) seen right}
        forwardRuns
        (replace {p = \left => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) left
          (partialCompose (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)))
            (runTraceEffectTransformation (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl))) source)}
          exact (generatedMonoidsCommute independent (actionOwner action) actor (\same => foreignActor (sym same))
            (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl))
            (TraceGenerator (IteratorForwardGenerator stage)) source))

    0 noUndefined : PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) Nothing (Just originalCorner) -> Void
    noUndefined PartialUndefined impossible
    noUndefined (PartialDefined _) impossible

    0 observeForeign : (afterOwn : EffectState name key value world) ->
      runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source = Just afterOwn ->
      (seen : Maybe (EffectState name key value world)) ->
      partialEffectMapFor edgeNameEq edgeKeyEq action tag before afterOwn = seen ->
      (exchangedCorner : EffectState name key value world **
        (partialEffectMapFor edgeNameEq edgeKeyEq action tag before afterOwn = Just exchangedCorner,
         EffectStateRelated keyEq exchangedCorner originalCorner))
    observeForeign afterOwn ownRead Nothing foreignRead =
      void (noUndefined (relatedAt Nothing (rewrite ownRead in trans (actualAt afterOwn) foreignRead)))
    observeForeign afterOwn ownRead (Just corner) foreignRead =
      case relatedAt (Just corner) (rewrite ownRead in trans (actualAt afterOwn) foreignRead) of
        PartialDefined framed => (corner ** (foreignRead, framed))

    0 observeOwn : (seen : Maybe (EffectState name key value world)) ->
      runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source = seen ->
      (afterOwn : EffectState name key value world ** exchangedCorner : EffectState name key value world **
        (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) source = Just afterOwn,
         partialEffectMapFor edgeNameEq edgeKeyEq action tag before afterOwn = Just exchangedCorner,
         EffectStateRelated keyEq exchangedCorner originalCorner))
    observeOwn Nothing ownRead = void (noUndefined (relatedAt Nothing (rewrite ownRead in Refl)))
    observeOwn (Just afterOwn) ownRead =
      case observeForeign afterOwn ownRead (partialEffectMapFor edgeNameEq edgeKeyEq action tag before afterOwn) Refl of
        (corner ** (foreignRead, framed)) => (afterOwn ** corner ** (ownRead, foreignRead, framed))
