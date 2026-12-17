module DGamma.CP5L3R65ReadPair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ReadOriginalUndoPair
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65Capital
import Decidable.Equality

%default total
%unbound_implicits off

||| Read both actual original spines on the common literal component.
public export
0 l3r65ReadPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
  (actor : name) -> (row : L3R65ActiveRow nameEq endL actor) ->
  L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row) (activeBit row)
    (activeTable row) (activeUndo row) (activeView row)
l3r65ReadPair inputs cap actor row =
  l3r48ReadOriginalUndoPair inputs (originalDemand cap) (originalProtocol cap) (originalAlignedL cap) (originalAlignedR cap)
    (originalDisciplineL cap) (originalDisciplineR cap) (originalValid cap) (originalEmpty cap)
    (originalQuietL cap) (originalQuietR cap) (originalNoFailureL cap) (originalNoFailureR cap)
    (originalTotalL cap) (originalTotalR cap) actor (activeComponent row) (activeParent row) (activeBit row)
    (activeTable row) (activeUndo row) (activeView row) (activeLookup row)
