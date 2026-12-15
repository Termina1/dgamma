module DGamma.R257TripleSourcePlacementBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254OriginalActionWord
import DGamma.R257InteriorLabel
import DGamma.R257InteriorWord
import DGamma.R257LateRootFourRejectsPlacement
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The authentic R252 original cannot be a Done canonical tape. Root4 is
||| declaration-free already at cut 3, with no intervening root input to 8.
public export
0 r257TripleSourcePlacementBlocked :
  {supportState, originalFinal : SystemState Nat R45Key R45Value Unit String} -> {order : List Nat} ->
  {original : Transitions (r250Cut 0) originalFinal} ->
  Not (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq supportState order original r252TripleTape)
r257TripleSourcePlacementBlocked = r257LateRootFourRejectsPlacement r252TripleTape
  (trans (cong (\word => head' (drop 8 word)) r254OriginalActionWord) Refl)
  (trans (cong (\word => r257InteriorWord (drop 3 (take 8 word))) r254OriginalActionWord) Refl)
