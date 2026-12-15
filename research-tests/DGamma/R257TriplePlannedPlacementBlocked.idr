module DGamma.R257TriplePlannedPlacementBlocked

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TriplePlanned
import DGamma.R252TripleReplay
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import DGamma.R256InterpretSemanticRoute
import DGamma.R257PlanSemanticRoute
import DGamma.R257PlannedEligibility
import DGamma.R256TripleObservations
import DGamma.R256TripleObservedPositive
import DGamma.R257ActualTriplePlacementBlocked
import DGamma.R257TriplePlannedOutputExact
import DGamma.R257TriplePlannedSelected
import Data.Maybe

%default total
%unbound_implicits off

||| The output selected by the native structural criterion still cannot be
||| the canonical right tape. Transport along the checked same-call equality.
public export
0 r257TriplePlannedPlacementBlocked :
  {supportState, originalFinal : SystemState Nat R45Key R45Value Unit String} -> {order : List Nat} ->
  {original : Transitions (r250Cut 0) originalFinal} ->
  Not (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq supportState order original
    (routeTrace (fst (snd (fst r257TriplePlannedSelected)))))
r257TriplePlannedPlacementBlocked {supportState} {order} {original} =
  replace {p = \output => Not (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq supportState order original
    (routeTrace output))} (sym r257TriplePlannedOutputExact) r257ActualTriplePlacementBlocked
