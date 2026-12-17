module DGamma.CP5L3R22LocateMarker

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ReadLivePrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Export the proven marker as a production located occurrence on the very
||| same original, with its source cut and physical ordinal still exact.
public export
0 l3r22LocateMarker :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {parent : name} -> {activation : RegistrationActivation name} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {index : RegistrationIndexState name} ->
  (opening : L3R22ParentOpening nameEq parent activation whole rest index) ->
  (marker : LocatedActionOccurrence (LBegin parent) whole **
    (locatedActionOrdinal marker = activationBeginOrdinal activation, actionBeforeState marker = markerBefore opening))
l3r22LocateMarker opening = case l3r22ReadLivePrefix (markerPrefix opening) of
  (prior ** (exact, count, _)) =>
    (MkLocatedActionOccurrence _ _ prior (markerEdge opening) (markerTail opening) (markerAction opening) exact **
     (count, Refl))
