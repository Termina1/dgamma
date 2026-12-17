module DGamma.R254SecondSyntaxOutcome

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R248CheckLegacyBlocks
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import DGamma.R253FiveGrammarDecision
import DGamma.R253SelectorSyntaxRefuses
import DGamma.R254SecondGuardEquivalence
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| On a supplied genuine first return, inspect old syntax rather than
||| assume semantic legacy suffices. Refusal identifies an actual wrapper;
||| approval retains the exact Just from the existing second selector.
||| No concrete branch or interpreter equation is chosen here.
public export
0 r254SecondSyntaxOutcome :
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
    (chosen : (secondSwap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1] **
      secondSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq secondSwap
        (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
      OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq secondSwap
        (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) **
     r252TripleSecondQuery first unique = Just chosen)
r254SecondSyntaxOutcome first unique = case r253FiveGrammarDecision (blockSwapOccurrenceCorrespondence first) (blockSwapBlocks first) of
  Left (wrapper, rejected) => Left (wrapper,
    r253SelectorSyntaxRefuses r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
      (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique) rejected)
  Right (legacy ** accepted) => Right (r251ReadJust (r252TripleSecondQuery first unique)
    (trans (r254SecondGuardEquivalence first unique) (cong isJust accepted)))
