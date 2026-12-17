module DGamma.R276MeasuredPairRetention

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R274WholeRightCoordinate
import DGamma.R275WholeLeftCoordinate
import DGamma.R275BlockHitAt
import DGamma.R275BlockImageRetention

%default total
%unbound_implicits off

||| Same-run count consumer, independent of how each actual located block was
||| licensed. The Whole alone determines the two physical image coordinates.
public export
0 r276MeasuredPairRetention : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  (right : O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) target
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  (left : O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) target
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  (R275BlockImageRetention (wholeBlockFiniteDerivation whole) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (measuredBlock right),
   R275BlockImageRetention (wholeBlockFiniteDerivation whole) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (measuredBlock left))
r276MeasuredPairRetention whole right left =
  (\hit, slot, bound, origin => keep right hit slot bound (r274WholeRightCoordinate whole hit slot bound origin),
   \hit, slot, bound, origin => keep left hit slot bound (r275WholeLeftCoordinate whole hit slot bound origin))
  where
    0 keep : {owner : name} -> {start, width : Nat} ->
      (placed : O19MeasuredBlock name key world error value nameEq keyEq owner target start width) ->
      {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
      (slot : Nat) -> LT slot width -> locatedActionOrdinal hit = start + slot ->
      (transitionCount (traceBeforeBlock (measuredBlock placed)) + slot = locatedActionOrdinal hit,
       LT slot (actorBlockTransitionCount (measuredBlock placed)),
       OccursIn (locatedTransition hit) (actorBlockTrace (measuredBlock placed)))
    keep placed hit slot inside coordinate =
      close (replace {p = LT slot} (sym (measuredWidth placed)) inside)
        (trans (cong (+ slot) (measuredStart placed)) (sym coordinate))
      where
        0 close : LT slot (actorBlockTransitionCount (measuredBlock placed)) ->
          transitionCount (traceBeforeBlock (measuredBlock placed)) + slot = locatedActionOrdinal hit ->
          (transitionCount (traceBeforeBlock (measuredBlock placed)) + slot = locatedActionOrdinal hit,
           LT slot (actorBlockTransitionCount (measuredBlock placed)),
           OccursIn (locatedTransition hit) (actorBlockTrace (measuredBlock placed)))
        close present actual = (actual, present, r275BlockHitAt (measuredBlock placed) hit slot present actual)
