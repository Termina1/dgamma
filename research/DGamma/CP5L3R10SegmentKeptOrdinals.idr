module DGamma.CP5L3R10SegmentKeptOrdinals

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the ordinal embedding actually certified by a deletion segment. The
||| source counter advances at every constructor; the survivor counter only
||| advances on a Keep. No action comparison or search chooses these pairs.
public export
0 l3r10SegmentKeptOrdinals :
  {nameEq : DecEq Nat} ->
  {deletable : Nat -> GenerationEnvironment Nat -> Action Nat Void (const Unit) Unit Void -> Type} ->
  {sourceFirst, sourceEnd, survivorFirst, survivorEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {source : Transitions sourceFirst sourceEnd} -> {survivor : Transitions survivorFirst survivorEnd} ->
  {site : Nat} -> {live : GenerationEnvironment Nat} ->
  (survivorSite : Nat) -> GenerationActionSubsequence nameEq deletable site live source survivor -> List (Nat, Nat)
l3r10SegmentKeptOrdinals survivorSite GenerationActionSubsequenceEnd = []
l3r10SegmentKeptOrdinals {site} survivorSite
  (KeepGenerationAction sourceEdge sourceRest survivorEdge survivorRest outside same later) =
  (site, survivorSite) :: l3r10SegmentKeptOrdinals (S survivorSite) later
l3r10SegmentKeptOrdinals survivorSite (DeleteGenerationAction edge rest inside later) =
  l3r10SegmentKeptOrdinals survivorSite later
