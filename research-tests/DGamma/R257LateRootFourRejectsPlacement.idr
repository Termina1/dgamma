module DGamma.R257LateRootFourRejectsPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249LocatePhysicalRead
import DGamma.R255RawReadFromWord
import DGamma.R257EarlierCutExcludesPlacement
import DGamma.R257InteriorWord
import DGamma.R257R45ChildDeclaredFree
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Root4 at ordinal eight cannot be canonically placed on an actual tape
||| whose interval [3,8) contains only the interior fragment. The witness
||| is the real located root occurrence and the strictly earlier cut 3.
public export
0 r257LateRootFourRejectsPlacement :
  {initial, final, originalFinal, supportState : SystemState Nat R45Key R45Value Unit String} ->
  {original : Transitions initial originalFinal} -> {order : List Nat} ->
  (tape : Transitions initial final) ->
  head' (drop 8 (o19ActionWord tape)) = Just (OInsert 4 Root r45Child) ->
  r257InteriorWord (drop 3 (take 8 (o19ActionWord tape))) = True ->
  Not (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq supportState order original tape)
r257LateRootFourRejectsPlacement tape rootAt interior placement =
  case r249LocatePhysicalRead tape 8 (OInsert 4 Root r45Child) (trans (r255RawReadFromWord tape 8) rootAt) of
    (birth ** position) => r257EarlierCutExcludesPlacement r45NameEq r45KeyEq r45Child r257R45ChildDeclaredFree
      tape birth 3 (replace {p = LT 3} (sym position) (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))
      (rewrite position in interior) (rootGenerationEarliestAvailable placement birth)
