module DGamma.CP5L3R27SplitGenerationScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the exact incoming generation scan at a supplied physical
||| prefix of its tape, without computing a replacement final index.
public export
0 l3r27SplitGenerationScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, middle, finalState : SystemState name key value world error} ->
  {start, last : Nat} -> {incoming, outgoing : GenerationEnvironment name} ->
  (prior : Transitions initial middle) -> (rest : Transitions middle finalState) ->
  GenerationTraceScan nameEq start incoming (appendTransitions prior rest) last outgoing ->
  (site : Nat ** live : GenerationEnvironment name **
    (site = transitionCount prior + start,
     GenerationTraceScan nameEq start incoming prior site live,
     GenerationTraceScan nameEq site live rest last outgoing))
l3r27SplitGenerationScan {start} {incoming} NoTransitions _ fullScan =
  (start ** incoming ** (Refl, GenerationTraceScanEnd, fullScan))
l3r27SplitGenerationScan {start} (MoreTransitions edge prior) rest (GenerationTraceScanStep _ _ tailScan) =
  case l3r27SplitGenerationScan prior rest tailScan of
    (site ** live ** (at, beforeCut, afterCut)) =>
      (site ** live ** (trans at (sym (plusSuccRightSucc (transitionCount prior) start)),
        GenerationTraceScanStep edge prior beforeCut, afterCut))
