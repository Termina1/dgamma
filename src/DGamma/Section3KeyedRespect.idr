module DGamma.Section3KeyedRespect

import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified
import DGamma.Section3PartialAlgebra

%default total

0 lookupReplaceHere : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (table : CoeffectContext key value) -> (old, next : value k) ->
  lookupBinding k table = Just old ->
  lookupBinding k (replaceBinding k next table) = Just next
lookupReplaceHere k (MkCoeffectContext entries _) old next found =
  lookupReplaceEntries k old next entries found

0 replaceRelated : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (eqs : (k : key) -> Equivalence (value k)) ->
  (k : key) -> (left, right : CoeffectContext key value) ->
  (x, y, x', y' : value k) ->
  lookupBinding k left = Just x -> lookupBinding k right = Just y ->
  TableRelated eqs left right -> relation (eqs k) x' y' ->
  TableRelated eqs (replaceBinding k x' left) (replaceBinding k y' right)
replaceRelated eqs k left right x y x' y' lx ry lr xy i with (decEq i k)
  replaceRelated eqs k left right x y x' y' lx ry lr xy k | Yes Refl = rewrite lookupReplaceHere k left x x' lx in
                 rewrite lookupReplaceHere k right y y' ry in BothPresent xy
  replaceRelated eqs k left right x y x' y' lx ry lr xy i | No other = rewrite lookupReplaceOther i k other x' left in
                 rewrite lookupReplaceOther i k other y' right in lr i

0 mapPartialRelation : {a, b : Type} -> {0 ra : a -> a -> Type} ->
  {0 rb : b -> b -> Type} -> {0 x, y : Maybe a} -> (f, g : a -> b) ->
  (forall u, v. ra u v -> rb (f u) (g v)) -> PartialRelated a ra x y ->
  PartialRelated b rb (map f x) (map g y)
mapPartialRelation f g fg PartialUndefined = PartialUndefined
mapPartialRelation f g fg (PartialDefined xy) = PartialDefined (fg xy)

0 inverseAbsent : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (f : PartialMap (value k)) -> (table : CoeffectContext key value) ->
  lookupBinding k table = Nothing -> liftedInverse k f table = Nothing
inverseAbsent k f table found with (lookupBinding k table)
  inverseAbsent k f table Refl | Nothing = Refl
  inverseAbsent k f table Refl | Just _ impossible

0 inversePresent : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (f : PartialMap (value k)) -> (table : CoeffectContext key value) ->
  (now : value k) -> lookupBinding k table = Just now ->
  liftedInverse k f table = map (\p => replaceBinding k p table) (f now)
inversePresent k f table now found with (lookupBinding k table)
  inversePresent k f table now Refl | Nothing impossible
  inversePresent k f table now Refl | Just now with (f now)
    inversePresent k f table now Refl | Just now | Nothing = Refl
    inversePresent k f table now Refl | Just now | Just prior = Refl

0 inverseRelated : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (eqs : (k : key) -> Equivalence (value k)) -> (k : key) ->
  (f, g : PartialMap (value k)) -> PartialMapsRelated (eqs k) f g ->
  PartialMapsRelated (tableEquivalence eqs) (liftedInverse k f) (liftedInverse k g)
inverseRelated {key} {value} eqs k f g fg {x} {y} lr =
  byLookup (lr k) Refl Refl
  where
  0 byLookup : {0 l, r : Maybe (value k)} ->
    MaybeRelated (value k) (relation (eqs k)) l r ->
    lookupBinding k x = l -> lookupBinding k y = r ->
    PartialRelated (CoeffectContext key value) (TableRelated eqs)
      (liftedInverse k f x) (liftedInverse k g y)
  byLookup BothAbsent lx ry = rewrite inverseAbsent k f x lx in
                             rewrite inverseAbsent k g y ry in PartialUndefined
  byLookup (BothPresent {x = left} {y = right} related) lx ry =
    rewrite inversePresent k f x left lx in
    rewrite inversePresent k g y right ry in
    mapPartialRelation
      (\p => replaceBinding k p x) (\q => replaceBinding k q y)
      (\pq => replaceRelated eqs k x y left right _ _ lx ry lr pq)
      (fg related)

public export
OutcomeEff : Type -> Type -> Type
OutcomeEff s o = s -> Maybe (s, PartialMap s, o)

public export
readLift : {key, o : Type} -> {value : key -> Type} ->
  {table : CoeffectContext key value} ->
  Maybe (LiftedOperationResult table o) -> Maybe (CoeffectContext key value,
    PartialMap (CoeffectContext key value), o)
readLift = map (\result => (liftedAfter result, liftedUndo result, liftedOutcome result))

public export
observe : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  KeyArgument suite op -> OutcomeEff (CoeffectContext key value) (KeyOutcome suite op)
observe keyEq suite op arg table = readLift {o = KeyOutcome suite op} (keyedApply @{keyEq} suite op arg table)

0 liftAbsent : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (op : CoeffectOperation (value k) a o) -> (arg : a) ->
  (table : CoeffectContext key value) -> lookupBinding k table = Nothing ->
  readLift (liftOperation k op arg table) = Nothing
liftAbsent k op arg table found with (lookupBinding k table)
  liftAbsent k op arg table Refl | Nothing = Refl
  liftAbsent k op arg table Refl | Just _ impossible

0 liftFailure : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (op : CoeffectOperation (value k) a o) -> (arg : a) ->
  (table : CoeffectContext key value) -> (old : value k) ->
  lookupBinding k table = Just old -> runOperation op arg old = Nothing ->
  readLift (liftOperation k op arg table) = Nothing
liftFailure k op arg table old found ran with (lookupBinding k table)
  liftFailure k op arg table old Refl ran | Nothing impossible
  liftFailure k op arg table old Refl ran | Just old with (runOperation op arg old)
    liftFailure k op arg table old Refl Refl | Just old | Nothing = Refl
    liftFailure k op arg table old Refl Refl | Just old | Just _ impossible

0 liftSuccess : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (op : CoeffectOperation (value k) a o) -> (arg : a) ->
  (table : CoeffectContext key value) -> (old, next : value k) ->
  (undo : PartialMap (value k)) -> (outcome : o) ->
  lookupBinding k table = Just old -> runOperation op arg old = Just (next,undo,outcome) ->
  readLift (liftOperation k op arg table) =
  Just (replaceBinding k next table, liftedInverse k undo, outcome)
liftSuccess k op arg (MkCoeffectContext entries unique) old next undo outcome found ran
    with (lookupBinding k (MkCoeffectContext entries unique))
  liftSuccess k op arg (MkCoeffectContext entries unique) old next undo outcome Refl ran |
    Nothing impossible
  liftSuccess k op arg (MkCoeffectContext entries unique) old next undo outcome Refl ran |
    Just old with (runOperation op arg old)
    liftSuccess k op arg (MkCoeffectContext entries unique) old next undo outcome Refl Refl |
      Just old | Nothing impossible
    liftSuccess k op arg (MkCoeffectContext entries unique) old next undo outcome Refl Refl |
      Just old | Just (next,undo,outcome) = Refl

0 respectsAs : (op : CoeffectOperation v a o) -> (eq : Equivalence v) ->
  valueEquivalence op = eq -> (arg : a) -> {0 x, y : v} -> relation eq x y ->
  OperationResultsRelated eq (runOperation op arg x) (runOperation op arg y)
respectsAs op _ Refl arg xy = operationRespects op arg xy

0 liftRespects : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (eqs : (i : key) -> Equivalence (value i)) -> (k : key) ->
  (op : CoeffectOperation (value k) a o) -> valueEquivalence op = eqs k -> (arg : a) ->
  {x,y : CoeffectContext key value} -> TableRelated eqs x y ->
  OperationResultsRelated (tableEquivalence eqs)
    (readLift (liftOperation k op arg x)) (readLift (liftOperation k op arg y))
liftRespects {key} {value} eqs k op uses arg {x} {y} xy = byLookup (xy k) Refl Refl
  where
  0 byResult : (l, r : value k) ->
    lookupBinding k x = Just l -> lookupBinding k y = Just r ->
    {0 p,q : Maybe (value k, PartialMap (value k), o)} ->
    OperationResultsRelated (eqs k) p q ->
    runOperation op arg l = p -> runOperation op arg r = q ->
    OperationResultsRelated (tableEquivalence eqs)
      (readLift (liftOperation k op arg x)) (readLift (liftOperation k op arg y))
  byResult l r lx ry ResultsUndefined lp rq =
    rewrite liftFailure k op arg x l lx lp in
    rewrite liftFailure k op arg y r ry rq in ResultsUndefined
  byResult l r lx ry (ResultsDefined {nextLeft} {nextRight} {undoLeft} {undoRight}
                                      {resultLeft} {resultRight} pr results undos) lp rq =
    rewrite liftSuccess k op arg x l nextLeft undoLeft resultLeft lx lp in
    rewrite liftSuccess k op arg y r nextRight undoRight resultRight ry rq in
    ResultsDefined (replaceRelated eqs k x y l r nextLeft nextRight lx ry xy pr)
      results (inverseRelated eqs k undoLeft undoRight undos)

  0 byLookup : {0 l,r : Maybe (value k)} ->
    MaybeRelated (value k) (relation (eqs k)) l r ->
    lookupBinding k x = l -> lookupBinding k y = r ->
    OperationResultsRelated (tableEquivalence eqs)
      (readLift (liftOperation k op arg x)) (readLift (liftOperation k op arg y))
  byLookup BothAbsent lx ry =
    rewrite liftAbsent k op arg x lx in
    rewrite liftAbsent k op arg y ry in ResultsUndefined
  byLookup (BothPresent lr) lx ry =
    byResult _ _ lx ry (respectsAs op (eqs k) uses arg lr) Refl Refl

||| Definition 24 lifts to the table relation of Definition 33.
public export
0 observeRespects : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> {x, y : CoeffectContext key value} ->
  TableRelated @{keyEq} (keyEquivalences suite) x y ->
  OperationResultsRelated (tableEquivalence @{keyEq} (keyEquivalences suite))
    (observe keyEq suite op arg x) (observe keyEq suite op arg y)
observeRespects keyEq suite op arg pr = liftRespects @{keyEq} (keyEquivalences suite)
  (operationKey suite op) (localOperation suite op) (localUsesKeyEquivalence suite op) arg pr
