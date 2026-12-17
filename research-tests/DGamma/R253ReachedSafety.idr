module DGamma.R253ReachedSafety

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R247SupportWordDecision
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SwapOrderWitness
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253GapFromContact
import DGamma.R253ReturnedChildExclusions
import DGamma.R253SafetyGuardPositive
import DGamma.R253SecondNomination
import DGamma.R253SecondSwap
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| On a reached R252-origin tape, both actual child guards are automatic.
||| The remaining inputs are the real windows' contact and early Begin.
public export
0 r253ReachedSafety :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  (blocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,2,1,4] tape) ->
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq tape) ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  transitionCount (prefixThroughBlock (decomposedBlock blocks 1 (There (There (There Here))))) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks 4 (There (There (There (There Here)))))) ->
  CheckedEarlyApplication Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (blockPreStart (decomposedBlock blocks 1 (There (There (There Here))))) (LBegin 4) LBeginTag ->
  isJust (r248CheckSwapSafety r45NameEq r45KeyEq r253SecondSwap blocks premises) = True
r253ReachedSafety blocks premises origins contact early =
  r253SafetyGuardPositive r45NameEq r45KeyEq r253SecondSwap blocks premises
    (There (There (There Here))) (There (There (There (There Here))))
    (BeforeThere (BeforeThere (BeforeThere (BeforeHere Here)))) (snd r253SecondNomination)
    (r253GapFromContact (decomposedBlock blocks 1 (There (There (There Here))))
      (decomposedBlock blocks 4 (There (There (There (There Here)))))
      (decomposedBlocksFollowOrder blocks 1 4 (There (There (There Here))) (There (There (There (There Here))))
        (BeforeThere (BeforeThere (BeforeThere (BeforeHere Here))))) contact)
    (snd (r253ReturnedChildExclusions origins (decomposedBlock blocks 1 (There (There (There Here))))))
    (fst (r253ReturnedChildExclusions origins (decomposedBlock blocks 4 (There (There (There (There Here)))))))
    early
