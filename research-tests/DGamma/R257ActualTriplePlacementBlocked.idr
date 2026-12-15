module DGamma.R257ActualTriplePlacementBlocked

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleReplay
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import DGamma.R256InterpretSemanticRoute
import DGamma.R256SemanticCertificate
import DGamma.R256TripleObservations
import DGamma.R256TripleObservedPositive
import DGamma.R257TripleReachedPlacementBlocked

%default total
%unbound_implicits off

||| Close the obstruction on the exact R256 interpreter output. It does
||| not exclude producing a different canonical tape with earlier Root4.
public export
0 r257ActualTriplePlacementBlocked :
  {supportState, originalFinal : SystemState Nat R45Key R45Value Unit String} -> {order : List Nat} ->
  {original : Transitions (r250Cut 0) originalFinal} ->
  Not (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq supportState order original
    (routeTrace (observedOutput (fst r256TripleObservedPositive))))
r257ActualTriplePlacementBlocked = r257TripleReachedPlacementBlocked (fst r256TripleObservedPositive)
