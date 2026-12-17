module DGamma.R272ScanCoreFinish

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvanceHead
import DGamma.R261ObserveAdvanceHead
import DGamma.R272CoreFinish

%default total
%unbound_implicits off

||| Inspect just the literal surviving owner core. A negative is no
||| selected Finish in this segment, not absence of all owner activity.
public export
0 r272ScanCoreFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) -> {first, bound : SystemState name key value world error} ->
  (core : Transitions first bound) -> Dec (R272CoreFinish owner core)
r272ScanCoreFinish nameEq owner NoTransitions = No (\hit => noOccurrenceInEmpty (finishOccurrence hit))
r272ScanCoreFinish nameEq owner (MoreTransitions edge rest) = case r261ObserveAdvanceHead nameEq owner edge of
  R261HeadFinish request rule => Yes (MkR272CoreFinish _ _ edge OccursHere request rule)
  R261HeadIter _ iter => keepTail (\(_, finish) => case trans (sym iter) finish of Refl impossible) (r272ScanCoreFinish nameEq owner rest)
  R261HeadStop other => keepTail (\(request, finish) => other (request, Right finish)) (r272ScanCoreFinish nameEq owner rest)
  where
    0 keepTail : Not (transitionAction edge = LAdvance owner, transitionTag edge = LFinishTag) ->
      Dec (R272CoreFinish owner rest) -> Dec (R272CoreFinish owner (MoreTransitions edge rest))
    keepTail _ (Yes (MkR272CoreFinish pre post picked there request tag)) =
      Yes (MkR272CoreFinish pre post picked (OccursLater there) request tag)
    keepTail headNo (No tailNo) = No (reject headNo tailNo)
      where
        0 reject : Not (transitionAction edge = LAdvance owner, transitionTag edge = LFinishTag) ->
          Not (R272CoreFinish owner rest) -> Not (R272CoreFinish owner (MoreTransitions edge rest))
        reject skip _ (MkR272CoreFinish _ _ _ OccursHere request tag) = skip (request, tag)
        reject _ skip (MkR272CoreFinish pre post picked (OccursLater there) request tag) =
          skip (MkR272CoreFinish pre post picked there request tag)
