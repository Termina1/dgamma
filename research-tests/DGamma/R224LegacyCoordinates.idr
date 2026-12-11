module DGamma.R224LegacyCoordinates

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.Core
import Decidable.Equality
import Data.Nat

%default total
%unbound_implicits off

||| The authentic two-slot classifier, evaluated in both directions. Its
||| inverse covers all natural coordinates, even those outside a trace.
export
0 legacyAdjacentInvolution : (point, n : Nat) ->
  fst (adjacentSwapOrdinalExhaustive point (fst (adjacentSwapOrdinalExhaustive point n))) = n
legacyAdjacentInvolution point n = sym
  (o19AdjacentSourceOrdinalExact point (fst (adjacentSwapOrdinalExhaustive point n)) n
    (o19AdjacentOrdinalSymmetric (snd (adjacentSwapOrdinalExhaustive point n))))

||| Swap the two coordinates at the authentic cut and nowhere else.
public export
legacyTransposeAt : Nat -> NameBijection Nat
legacyTransposeAt point = MkNameBijection
  (\n => fst (adjacentSwapOrdinalExhaustive point n))
  (\n => fst (adjacentSwapOrdinalExhaustive point n))
  (legacyAdjacentInvolution point) (legacyAdjacentInvolution point)
