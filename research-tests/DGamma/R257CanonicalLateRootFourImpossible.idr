module DGamma.R257CanonicalLateRootFourImpossible

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R257InteriorWord
import DGamma.R257LateRootFourRejectsPlacement
import Data.List

%default total
%unbound_implicits off

||| Independently of the chosen original or support word, a canonical
||| schedule cannot retain this late-root prefix. Merely producing a
||| different tape with the same prefix cannot discharge A8 either.
public export
0 r257CanonicalLateRootFourImpossible :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {original : Transitions initial final} ->
  (schedule : CanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq original) ->
  head' (drop 8 (o19ActionWord (canonicalTrace schedule))) = Just (OInsert 4 Root r45Child) ->
  r257InteriorWord (drop 3 (take 8 (o19ActionWord (canonicalTrace schedule)))) = True -> Void
r257CanonicalLateRootFourImpossible schedule rootAt interior =
  r257LateRootFourRejectsPlacement (canonicalTrace schedule) rootAt interior (inputPlacement schedule)
