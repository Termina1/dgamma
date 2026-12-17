module DGamma.R253TripleInterpreterOutcome

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R250NativeCuts
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RequestedCertificate
import DGamma.R252RouteFinite
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleRoute
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import Data.List.Elem

%default total
%unbound_implicits off

||| Fixture interpreter readback indexed by its actual first selected
||| packet. The admitted-grammar branch retains live contact and Begin
||| inputs; the syntax-refusal branch makes no readiness claim.
public export
0 R253TripleInterpreterOutcome :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape ->
  (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4] **
   safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises **
   OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises safe) -> Type
R253TripleInterpreterOutcome premises unique (_ ** _ ** first) =
  Either ((actor : Nat ** member : Elem actor [0,3,2,1,4] **
    (legacyBodySyntax (blockActorOnly (decomposedBlock (blockSwapBlocks first) actor member)) = False,
     legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock (blockSwapBlocks first) actor member)) = True)),
    r252TripleSecondQuery first unique = Nothing,
    r252InterpretLegacyRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks premises unique =
      Left (R252RefusedLater R252RefusedHere))
    (transitionCount (prefixThroughBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) =
       transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 4 (There (There (There (There Here)))))) ->
     CheckedEarlyApplication Nat R45Key Unit String R45Value r45NameEq r45KeyEq
       (blockPreStart (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) (LBegin 4) LBeginTag ->
     (selected : (secondSwap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1] **
       secondSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
       OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) **
       (r252TripleSecondQuery first unique = Just selected,
        (out : R252RouteOutput Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
          r252TripleTape r252TripleBlocks premises **
          (r252InterpretLegacyRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks premises unique = Right out,
           R252RequestedCertificate r252TripleRoute (routePermutation out),
           finiteAdjacentSwapNodeCount (r252RouteFinite out) =
             finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first)) +
             finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation (snd (snd selected)))))))))
