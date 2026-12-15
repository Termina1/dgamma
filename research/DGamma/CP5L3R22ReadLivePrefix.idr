module DGamma.CP5L3R22ReadLivePrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R11PlainLiveAdvance
import DGamma.CP5L3R11GeneratedLiveAdvance
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ExtendLiveScan
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the already-consumed native prefix, its actual length, and the
||| generation-only scan of just those same edges. Retention and deletion
||| classifications affect other index coordinates, not this live projection.
public export
0 l3r22ReadLivePrefix :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  L3R22IndexPrefix nameEq whole rest site index ->
  (prior : Transitions initial current **
    ( appendTransitions prior rest = whole, transitionCount prior = site,
      GenerationTraceScan nameEq Z [] prior site (indexedLiveGenerations index) ))
l3r22ReadLivePrefix {name} {key} {world} {error} {value} {nameEq} {initial} {finalState} {whole} scanned = read scanned
  where
    0 promote : {first, middle : SystemState name key value world error} ->
      {at : Nat} -> {oldIndex, newIndex : RegistrationIndexState name} ->
      (edge : Transition first middle) -> (tail : Transitions middle finalState) ->
      (indexedLiveGenerations newIndex = advanceGenerationEnvironment @{nameEq} at
        (transitionAction edge) (indexedLiveGenerations oldIndex)) ->
      (prior : Transitions initial first **
        (appendTransitions prior (MoreTransitions edge tail) = whole, transitionCount prior = at,
         GenerationTraceScan nameEq Z [] prior at (indexedLiveGenerations oldIndex))) ->
      (prior : Transitions initial middle **
        (appendTransitions prior tail = whole, transitionCount prior = S at,
         GenerationTraceScan nameEq Z [] prior (S at) (indexedLiveGenerations newIndex)))
    promote edge tail live (prior ** (same, count, scan)) =
      case l3r22ExtendLiveScan prior scan edge tail of
        (extended ** (appended, longer, next)) =>
          (extended ** (trans appended same, trans longer (cong S count),
            replace {p = GenerationTraceScan nameEq Z [] extended _} (sym live) next))

    0 read : {hereState : SystemState name key value world error} ->
      {tape : Transitions hereState finalState} -> {at : Nat} -> {oldIndex : RegistrationIndexState name} ->
      L3R22IndexPrefix nameEq whole tape at oldIndex ->
      (prior : Transitions initial hereState **
        (appendTransitions prior tape = whole, transitionCount prior = at,
         GenerationTraceScan nameEq Z [] prior at (indexedLiveGenerations oldIndex)))
    read (L3R22AtOrigin _) = (NoTransitions ** (Refl, Refl, GenerationTraceScanEnd))
    read (L3R22PastOrdinary {site} {index} action edge tail shape ordinary prior) =
      promote {oldIndex = index} {newIndex = advanceRegistrationIndex @{nameEq} site action index} edge tail (trans (l3r11PlainLiveAdvance nameEq site action index)
        (cong (\observed => advanceGenerationEnvironment @{nameEq} site observed (indexedLiveGenerations index)) (sym shape))) (read prior)
    read (L3R22PastDeleted {site} {index} {child} {parent} {component} edge tail shape deleted prior) =
      promote {oldIndex = index} {newIndex = advanceDeletedRegistrationIndex @{nameEq} site child parent component index} edge tail (trans (fst (l3r11GeneratedLiveAdvance nameEq site child parent component index))
        (cong (\observed => advanceGenerationEnvironment @{nameEq} site observed (indexedLiveGenerations index)) (sym shape))) (read prior)
    read (L3R22PastRetained {site} {index} {child} {parent} {component} edge tail shape retained prior) =
      promote {oldIndex = index} {newIndex = advanceSurvivingRegistrationIndex @{nameEq} site child parent component index} edge tail (trans (snd (l3r11GeneratedLiveAdvance nameEq site child parent component index))
        (cong (\observed => advanceGenerationEnvironment @{nameEq} site observed (indexedLiveGenerations index)) (sym shape))) (read prior)
