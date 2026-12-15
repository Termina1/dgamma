module DGamma.R270ReadWindowControlPhase

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R247ControlPhase
import DGamma.R247ReadControlPhase
import DGamma.R267ControlPhases
import DGamma.R269LocalHit
import DGamma.R270ControlInWindow

%default total
%unbound_implicits off

||| Transport only the lookup to the equal local pre-state. Reinvert the
||| actual aligned local edge to read its own phase and actual successor.
public export
0 r270ReadWindowControlPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {segment : Transitions start end} ->
  AlignedTransitions name key world error value nameEq keyEq segment ->
  {root : name} -> {action : Action name key value world error} -> {control : O19LocalControl root action} ->
  {hit : LocatedActionOccurrence action target} -> (phase : R267ControlPhases chain control hit) ->
  {component : Component key value world error} -> {birth : LocatedActionOccurrence (OInsert root Root component) target} ->
  (observed : R270ControlInWindow front segment phase birth) ->
  (lookupFiber @{nameEq} root (registry (actionBeforeState (localHit (controlInWindow observed)))) = Just (controlNewRow (controlRowsAtCuts phase)),
   fiberParent (controlNewRow (controlRowsAtCuts phase)) = Root,
   R247ControlPhase nameEq control (actionBeforeState (localHit (controlInWindow observed)))
     (actionAfterState (localHit (controlInWindow observed))) (transitionTag (locatedTransition (localHit (controlInWindow observed))))
     (controlNewRow (controlRowsAtCuts phase)))
r270ReadWindowControlPhase {nameEq} {keyEq} aligned {root} {control} phase observed =
  invertLocal (replace {p = \state => lookupFiber @{nameEq} root (registry state) = Just (controlNewRow (controlRowsAtCuts phase))}
    (localBefore (controlInWindow observed)) (controlNewFound (controlRowsAtCuts phase)))
  where
    0 invertLocal : (lookupFiber @{nameEq} root (registry (actionBeforeState (localHit (controlInWindow observed)))) = Just (controlNewRow (controlRowsAtCuts phase))) ->
      (lookupFiber @{nameEq} root (registry (actionBeforeState (localHit (controlInWindow observed)))) = Just (controlNewRow (controlRowsAtCuts phase)),
       fiberParent (controlNewRow (controlRowsAtCuts phase)) = Root,
       R247ControlPhase nameEq control (actionBeforeState (localHit (controlInWindow observed)))
        (actionAfterState (localHit (controlInWindow observed))) (transitionTag (locatedTransition (localHit (controlInWindow observed))))
        (controlNewRow (controlRowsAtCuts phase)))
    invertLocal found = (found, returnedControlRoot phase,
      r247ReadControlPhase nameEq keyEq aligned root control (localHit (controlInWindow observed)) (controlNewRow (controlRowsAtCuts phase)) found)
