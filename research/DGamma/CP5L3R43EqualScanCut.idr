module DGamma.CP5L3R43EqualScanCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R43GenerationAtCut
import DGamma.CP5L3R43ScanCutReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Two actual empty-origin scans stop at the same physical cut of one
||| tape. The observed environments agree without comparing proof fields.
public export
0 l3r43EqualScanCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, middleA, middleB, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {endA, endB : Nat} -> {liveA, liveB : GenerationEnvironment name} ->
  {priorA : Transitions initial middleA} -> {priorB : Transitions initial middleB} ->
  (restA : Transitions middleA finalState) -> (restB : Transitions middleB finalState) ->
  appendTransitions priorA restA = appendTransitions priorB restB ->
  transitionCount priorA = transitionCount priorB ->
  GenerationTraceScan nameEq Z [] priorA endA liveA ->
  GenerationTraceScan nameEq Z [] priorB endB liveB ->
  liveA = liveB
l3r43EqualScanCut {nameEq} {priorA} {priorB} restA restB whole count scanA scanB =
  trans (sym (l3r43ScanCutReadback restA scanA))
    (trans (cong (l3r43GenerationAtCut nameEq (transitionCount priorA) Z []) whole)
      (trans (cong (\at => l3r43GenerationAtCut nameEq at Z [] (appendTransitions priorB restB)) count)
        (l3r43ScanCutReadback restB scanB)))
