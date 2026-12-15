module DGamma.R257TripleReachedPlacementBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252RouteOutput
import DGamma.R252TripleBlocks
import DGamma.R252TripleRoute
import DGamma.R256SemanticCertificate
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R255SecondReturnLabelWord
import DGamma.R256TripleObservations
import DGamma.R257InteriorLabel
import DGamma.R257InteriorWord
import DGamma.R257LateRootFourRejectsPlacement
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The observed semantic return is not made canonical by reaching the
||| desired actor order. The return's own Root4 birth still fails A8.
public export
0 r257TripleReachedPlacementBlocked :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape} ->
  (observations : R256TripleObservations premises unique) ->
  {supportState, originalFinal : SystemState Nat R45Key R45Value Unit String} -> {order : List Nat} ->
  {original : Transitions (r250Cut 0) originalFinal} ->
  Not (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq supportState order original
    (routeTrace (observedOutput observations)))
r257TripleReachedPlacementBlocked observations = r257LateRootFourRejectsPlacement (routeTrace (observedOutput observations))
  (trans (cong (\word => head' (drop 8 word)) (observedWord observations)) Refl)
  (trans (cong (\word => r257InteriorWord (drop 3 (take 8 word))) (observedWord observations)) Refl)
