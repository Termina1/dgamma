module DGamma.CP5L3R22ParentBirthBeforeMarker

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ReadLivePrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the matched parent's exact stamp to its own birth, in the actual
||| prefix BEFORE the marker. It may be external or generated; this alone
||| does not say that the parent's birth was itself retained by a scanner.
public export
0 l3r22ParentBirthBeforeMarker :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {parent : name} -> {activation : RegistrationActivation name} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {index : RegistrationIndexState name} ->
  (opening : L3R22ParentOpening nameEq parent activation whole rest index) ->
  (beforeMarker : Transitions initial (markerBefore opening) **
    ( appendTransitions beforeMarker (MoreTransitions (markerEdge opening) (markerTail opening)) = whole,
      CurrentGenerationBirth name key world error value beforeMarker parent (activationParentGeneration activation) ))
l3r22ParentBirthBeforeMarker {name} {key} {world} {error} {value} {nameEq} {parent} {activation} opening =
  case l3r22ReadLivePrefix (markerPrefix opening) of
    (beforeMarker ** (decomposition, _, live)) => (beforeMarker **
      (decomposition, currentBirthFromGenerationScan name key world error value nameEq beforeMarker
        (activationBeginOrdinal activation) (indexedLiveGenerations (markerIndex opening)) live parent
        (activationParentGeneration activation) (stampAtMarker opening)))
