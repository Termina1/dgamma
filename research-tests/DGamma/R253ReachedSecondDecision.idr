module DGamma.R253ReachedSecondDecision

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R247SupportWordDecision
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253FiveGrammarDecision
import DGamma.R253ReachedSafety
import DGamma.R253SecondNomination
import DGamma.R253SecondSwap
import DGamma.R253SelectorExact
import DGamma.R253SelectorSyntaxRefuses
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual 1/4 request without evaluating a returned tape.
||| A rejected grammar identifies a real body and the exact Nothing.
||| A passing grammar still requires contact and early Begin on this tape.
public export
0 r253ReachedSecondDecision :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> (tape : Transitions initial final) ->
  (blocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,2,1,4] tape) ->
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq tape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq tape) ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  Either ((actor : Nat ** member : Elem actor [0,3,2,1,4] **
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks actor member)) = False,
     legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock blocks actor member)) = True)),
    r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1] tape blocks premises unique = Nothing)
    (transitionCount (prefixThroughBlock (decomposedBlock blocks 1 (There (There (There Here))))) =
       transitionCount (traceBeforeBlock (decomposedBlock blocks 4 (There (There (There (There Here)))))) ->
     CheckedEarlyApplication Nat R45Key Unit String R45Value r45NameEq r45KeyEq
       (blockPreStart (decomposedBlock blocks 1 (There (There (There Here))))) (LBegin 4) LBeginTag ->
     (selected : (swap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1] **
       safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap tape blocks premises **
       OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap tape blocks premises safe) **
       r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1] tape blocks premises unique = Just selected))
r253ReachedSecondDecision tape blocks premises unique origins =
  case r253FiveGrammarDecision origins blocks of
    Left (whereBlocked, refused) => Left (whereBlocked,
      r253SelectorSyntaxRefuses r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1] tape blocks premises unique refused)
    Right (legacy ** wrapped) => Right (\contact, early =>
      case r251ReadJust (r248CheckSwapSafety r45NameEq r45KeyEq r253SecondSwap blocks premises)
        (r253ReachedSafety blocks premises origins contact early) of
        (safe ** exact) =>
          ((r253SecondSwap ** safe ** o19ActualOperationalBlockSwap r45NameEq r45KeyEq r45Protocol r253SecondSwap
              tape blocks premises safe unique legacy) **
           r253SelectorExact r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1] tape blocks premises unique
             r253SecondSwap safe legacy (fst r253SecondNomination) exact wrapped))
