module DGamma.R246R189PlacementConsumer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R245R189OperationalPermutation
import DGamma.R246OperationalPlacement
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply the production-placement transport at the checked R189 caller's
||| actual reached tape, not just at a permutation with the same word.
||| Placement of a canonical trace from that reached tape is still input.
public export
0 r246R189PlacementConsumer :
  {canonicalEnd, support : SystemState Nat R45Key R45Value Unit String} -> {order : List Nat} ->
  {canonical : Transitions (restoredIndependentState 0) canonicalEnd} ->
  CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq support order
    (blockSwapTrace restoredR189Supported) canonical ->
  CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq support order
    (restoredIndependentTrace False) canonical
r246R189PlacementConsumer placement =
  r246OperationalPlacement r45Protocol r45NameEq r45KeyEq r245R189OperationalPermutation placement
