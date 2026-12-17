module DGamma.R213LocalRowMaps

import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| On arbitrary effect origins, a defined map changes only the actor's row,
||| with an endomorphism that reads only that row, and preserves ambient world.
||| Preserve complete exact rows here (not merely their ordered bindings).
public export
record TotalRowMap (name, key, world : Type) (value : key -> Type)
  (actor : name) (runtime : PartialEffectMap name key value world) where
  constructor MkTotalRowMap
  rowAction : CoeffectContext key value -> CoeffectContext key value
  0 rowResult : (origin : EffectState name key value world) ->
    (output : EffectState name key value world **
      (runtime origin = Just output,
       effectAmbient output = effectAmbient origin,
       effectTables output actor = rowAction (effectTables origin actor),
       (other : name) -> Not (other = actor) -> effectTables output other = effectTables origin other))

0 observedRowWrite : {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor, selected : name) ->
  (table : CoeffectContext key value) -> (origin : EffectState name key value world) ->
  (observed : Dec (selected = actor)) -> decEq @{nameEq} selected actor = observed ->
  effectTables (setEffectTable @{nameEq} actor table origin) selected =
    (case observed of Yes _ => table; No _ => effectTables origin selected)
observedRowWrite nameEq actor selected table origin (Yes same) exact =
  rewrite exact in case same of Refl => Refl
observedRowWrite nameEq actor selected table origin (No different) exact =
  rewrite exact in Refl

||| Native row writes, including constant installation and empty clearing.
public export
0 totalRowWrite : {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (update : CoeffectContext key value -> CoeffectContext key value) ->
  TotalRowMap name key world value actor
    (\origin => Just (setEffectTable @{nameEq} actor (update (effectTables origin actor)) origin))
totalRowWrite nameEq actor update = MkTotalRowMap update outputs
  where
    0 outputs : (origin : EffectState name key value world) ->
      (output : EffectState name key value world **
        (Just (setEffectTable @{nameEq} actor (update (effectTables origin actor)) origin) = Just output,
         effectAmbient output = effectAmbient origin,
         effectTables output actor = update (effectTables origin actor),
         (other : name) -> Not (other = actor) -> effectTables output other = effectTables origin other))
    outputs origin = (setEffectTable @{nameEq} actor (update (effectTables origin actor)) origin **
      (Refl, Refl, own origin (decEq @{nameEq} actor actor) Refl,
       \other, different => foreignAt origin other different (decEq @{nameEq} other actor) Refl))
      where
        0 own : (origin : EffectState name key value world) ->
          (observed : Dec (actor = actor)) -> decEq @{nameEq} actor actor = observed ->
          effectTables (setEffectTable @{nameEq} actor (update (effectTables origin actor)) origin) actor = update (effectTables origin actor)
        own origin observed@(Yes same) exact = observedRowWrite nameEq actor actor (update (effectTables origin actor)) origin observed exact
        own origin (No different) exact = void (different Refl)
        0 foreignAt : (origin : EffectState name key value world) -> (other : name) -> Not (other = actor) ->
          (observed : Dec (other = actor)) -> decEq @{nameEq} other actor = observed ->
          effectTables (setEffectTable @{nameEq} actor (update (effectTables origin actor)) origin) other = effectTables origin other
        foreignAt origin other different (Yes same) exact = void (different same)
        foreignAt origin other _ observed@(No different) exact = observedRowWrite nameEq actor other (update (effectTables origin actor)) origin observed exact

public export
0 totalRowIdentity : {name, key, world : Type} -> {value : key -> Type} ->
  (actor : name) -> TotalRowMap name key world value actor partialIdentity
totalRowIdentity actor = MkTotalRowMap id (\origin => (origin ** (Refl, Refl, Refl, \other, different => Refl)))

||| Composing two owned transformers combines their row endomorphisms; no
||| function extensionality, quotient compatibility, or proof irrelevance.
public export
0 totalRowCompose : {name, key, world : Type} -> {value : key -> Type} ->
  {actor : name} -> {after, before : PartialEffectMap name key value world} ->
  TotalRowMap name key world value actor after ->
  TotalRowMap name key world value actor before ->
  TotalRowMap name key world value actor (partialCompose after before)
totalRowCompose {after} {before} second first =
  MkTotalRowMap (rowAction second . rowAction first) (\origin =>
    case rowResult first origin of
      (middle ** (beforeRuns, middleWorld, middleRow, middleForeign)) =>
        case rowResult second middle of
          (output ** (afterRuns, outputWorld, outputRow, outputForeign)) =>
            (output ** (rewrite beforeRuns in afterRuns,
              trans outputWorld middleWorld,
              trans outputRow (cong (rowAction second) middleRow),
              \other, distinct => trans (outputForeign other distinct) (middleForeign other distinct))))

||| The two concrete orders are both defined. Compare worlds by equality
||| and each table by the relevant owned/foreign law; no empty-key argument.
public export
0 distinctTotalRowsCommute : {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (left = right) ->
  {leftMap, rightMap : PartialEffectMap name key value world} ->
  TotalRowMap name key world value left leftMap ->
  TotalRowMap name key world value right rightMap ->
  PartialCommute (EffectStateEquivalence keyEq) leftMap rightMap
distinctTotalRowsCommute nameEq keyEq left right distinct leftOwned rightOwned origin =
  case rowResult leftOwned origin of
    (leftState ** (leftRuns, leftWorld, leftRow, leftOther)) =>
      case rowResult rightOwned origin of
        (rightState ** (rightRuns, rightWorld, rightRow, rightOther)) =>
          case rowResult leftOwned rightState of
            (lr ** (lrRuns, lrWorld, lrRow, lrOther)) =>
              case rowResult rightOwned leftState of
                (rl ** (rlRuns, rlWorld, rlRow, rlOther)) =>
                  rewrite rightRuns in rewrite leftRuns in rewrite lrRuns in rewrite rlRuns in
                    PartialDefined (MkEffectStateRelated
                      (trans (trans lrWorld rightWorld) (sym (trans rlWorld leftWorld)))
                      (\candidate => cong bindings (case decEq @{nameEq} candidate left of
                        Yes sameLeft => case sameLeft of
                          Refl => trans lrRow (trans (cong (rowAction leftOwned) (rightOther left distinct))
                            (sym (trans (rlOther left distinct) leftRow)))
                        No offLeft => case decEq @{nameEq} candidate right of
                          Yes sameRight => case sameRight of
                            Refl => trans (trans (lrOther right offLeft) rightRow)
                              (sym (trans rlRow (cong (rowAction rightOwned) (leftOther right offLeft))))
                          No offRight => trans (trans (lrOther candidate offLeft) (rightOther candidate offRight))
                            (sym (trans (rlOther candidate offRight) (leftOther candidate offLeft))))))

public export
0 totalRowCongruence : {name, key, world : Type} -> {value : key -> Type} ->
  {actor : name} -> {runtime, known : PartialEffectMap name key value world} ->
  ((origin : EffectState name key value world) -> runtime origin = known origin) ->
  TotalRowMap name key world value actor known -> TotalRowMap name key world value actor runtime
totalRowCongruence same law = MkTotalRowMap (rowAction law) (\origin =>
  case rowResult law origin of
    (output ** (runs, worldSame, own, foreignRows)) => (output ** (trans (same origin) runs, worldSame, own, foreignRows)))

||| The complete Def.60 monoids, not just individual reachable forward
||| steps. The other argument must verify genuine iterator outcomes.
public export
0 traceIndependentFromTotalRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  ((actor : name) -> (generator : TraceEffectGenerator name key world error value actor trace) ->
    TotalRowMap name key world value actor (traceGeneratorMap generator)) ->
  ((left, right : name) -> Not (left = right) ->
    (stage : IteratorStage name key world error value left trace) ->
    (foreign : TraceEffectTransformation name key world error value right trace) ->
    (origin : EffectState name key value world) ->
    IteratorOutcomeStableUnder keyEq stage (runTraceEffectTransformation foreign) origin) ->
  TraceIndependent name key world error value keyEq trace
traceIndependentFromTotalRows nameEq keyEq generatorRows iteratorStability =
  MkTraceIndependent (\left, right, distinct, ls, rs =>
    distinctTotalRowsCommute nameEq keyEq left right distinct (allRows left ls) (allRows right rs)) iteratorStability
  where
    0 allRows : (actor : name) -> (t : TraceEffectTransformation name key world error value actor trace) ->
      TotalRowMap name key world value actor (runTraceEffectTransformation t)
    allRows actor TraceIdentity = totalRowIdentity actor
    allRows actor (TraceGenerator generator) = generatorRows actor generator
    allRows actor (TraceCompose after before) = totalRowCompose (allRows actor after) (allRows actor before)
