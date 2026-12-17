module DGamma.CP5L3R22CarryOpening

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ParentBoundary
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ParentSpan
import DGamma.CP5L3R22UnbrokenLiveStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Carry a marker over one boundary-free checked edge with the exact native
||| live update. The proof extends the physical gap instead of re-locating
||| the marker heuristically by name or by an ordinal comparison.
public export
0 l3r22CarryOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {parent : name} -> {activation : RegistrationActivation name} ->
  {initial, current, middle, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {index, nextIndex : RegistrationIndexState name} ->
  (site : Nat) -> (edge : Transition current middle) -> (tail : Transitions middle finalState) ->
  (action : Action name key value world error) -> transitionAction edge = action ->
  indexedLiveGenerations nextIndex = advanceGenerationEnvironment @{nameEq} site action (indexedLiveGenerations index) ->
  Not (L3R22ParentBoundary parent action) ->
  L3R22ParentOpening nameEq parent activation whole (MoreTransitions edge tail) index ->
  L3R22ParentOpening nameEq parent activation whole tail nextIndex
l3r22CarryOpening {nameEq} {parent} {index} site edge tail action shape live clear
  (MkL3R22ParentOpening before opened atMarker marker following scanned exact stamped gap currentStamp) =
  MkL3R22ParentOpening before opened atMarker marker following scanned exact stamped
    (L3R22SpanExtend edge tail (\hit => clear (replace {p = L3R22ParentBoundary parent} shape hit)) gap)
    (trans (cong (lookupCurrentGeneration @{nameEq} parent) live)
      (trans (l3r22UnbrokenLiveStamp nameEq site parent action (indexedLiveGenerations index) clear) currentStamp))
