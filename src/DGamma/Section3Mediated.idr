module DGamma.Section3Mediated

import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified
import DGamma.Section3PartialAlgebra
import DGamma.Section3KeyedRespect
import DGamma.Section3Branching

%default total

public export
observations : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  KeyedOperationSuite key value -> Equivalence (CoeffectContext key value)
observations keyEq suite = tableEquivalence @{keyEq} (keyEquivalences suite)

public export
0 observeEffect : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (x : CoeffectContext key value) ->
  keyedPartialEff @{keyEq} suite op arg x = forgetOutcome (observe keyEq suite op arg x)
observeEffect keyEq suite op arg x with (keyedApply @{keyEq} suite op arg x)
  _ | Nothing = Refl
  _ | Just res = Refl

public export
0 mediatedBranch : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (rest : KeyOutcome suite op -> Mediated suite) ->
  (x : CoeffectContext key value) ->
  runMediated @{keyEq} suite (Stage op arg rest) x =
  branch (\b => runMediated @{keyEq} suite (rest b)) (observe keyEq suite op arg x)
mediatedBranch keyEq suite op arg rest x with (keyedApply @{keyEq} suite op arg x)
  _ | Nothing = Refl
  mediatedBranch keyEq suite op arg rest x | Just res
      with (runMediated @{keyEq} suite (rest (liftedOutcome res)) (liftedAfter res))
    mediatedBranch keyEq suite op arg rest x | Just res | Nothing = Refl
    mediatedBranch keyEq suite op arg rest x | Just res | Just (next,undo) = Refl

||| Definition 36 for a whole continuation tree, including two related
||| origins whose equivalent operation outputs select the same branch.
public export
0 mediatedRespects : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p : Mediated suite) ->
  EffectRespects (observations keyEq suite) (runMediated @{keyEq} suite p)
mediatedRespects keyEq suite Done {x} {y} pr = EffectDefined pr PartialDefined
mediatedRespects keyEq suite (Stage op arg rest) {x} {y} pr =
  rewrite mediatedBranch keyEq suite op arg rest x in
  rewrite mediatedBranch keyEq suite op arg rest y in
  branchRespects (observations keyEq suite) (\b => runMediated @{keyEq} suite (rest b))
    (\b => mediatedRespects keyEq suite (rest b)) (observeRespects keyEq suite op arg pr)

||| The complete effect diagram for a program against a single map, assuming
||| the stage diagrams for every operation in its continuation tree.
public export
0 mediatedLaw : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p : Mediated suite) ->
  (foreign : PartialMap (CoeffectContext key value)) ->
  ((op : KeyOpCode suite) -> (arg : KeyArgument suite op) -> Occurs suite op p ->
    StageLaw (observations keyEq suite) (observe keyEq suite op arg) foreign) ->
  EffectLaw (observations keyEq suite) (runMediated @{keyEq} suite p) foreign
mediatedLaw keyEq suite Done foreign laws = identityEffectLaw (observations keyEq suite) foreign
mediatedLaw keyEq suite (Stage op arg rest) foreign laws =
  effectLawVia (observations keyEq suite) _ _ foreign (mediatedBranch keyEq suite op arg rest)
    (branchEffectLaw (observations keyEq suite) foreign (observe keyEq suite op arg)
      (\x => observeRespects keyEq suite op arg (tableRelatedRefl @{keyEq}
        (keyEquivalences suite) x)) (laws op arg OccursHere)
      (\b => runMediated @{keyEq} suite (rest b))
      (\b => mediatedRespects keyEq suite (rest b))
      (\b => mediatedLaw keyEq suite (rest b) foreign
        (\next, arg', occurs => laws next arg' (OccursLater b occurs))))
