module DGamma.R253FirstReturnSecondDecision

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import DGamma.R253ReachedSecondDecision
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize the decision to R252's actual second query, with every
||| index (including unique births) on the first step's returned tape.
public export
0 r253FirstReturnSecondDecision :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  Either ((actor : Nat ** member : Elem actor [0,3,2,1,4] **
    (legacyBodySyntax (blockActorOnly (decomposedBlock (blockSwapBlocks first) actor member)) = False,
     legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock (blockSwapBlocks first) actor member)) = True)),
    r252TripleSecondQuery first unique = Nothing)
    (transitionCount (prefixThroughBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) =
       transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 4 (There (There (There (There Here)))))) ->
     CheckedEarlyApplication Nat R45Key Unit String R45Value r45NameEq r45KeyEq
       (blockPreStart (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) (LBegin 4) LBeginTag ->
     (selected : (secondSwap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1] **
       secondSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
       OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) **
       r252TripleSecondQuery first unique = Just selected))
r253FirstReturnSecondDecision first unique =
  r253ReachedSecondDecision (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
    (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
    (blockSwapOccurrenceCorrespondence first)
