module DGamma.L2R42PhaseTriple

import Builtin
import Prelude.Basics
import Prelude.Types
import Control.Relation
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30ThreeReleased
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RawWhole
import DGamma.L2R32RosterStem
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseTriple
import DGamma.L2R42Synthesis
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalizeTriple
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Extensional uniqueness for ranked distinct finite words. The two
||| least elements are equal by Nat antisymmetry, then both inclusions
||| descend to the remaining actors without forgetting distinctness.
export
0 rankedDistinctUnique : (left, right : List Nat) ->
  (0 rankedLeft : RankedReleaseWord left) -> (0 rankedRight : RankedReleaseWord right) ->
  (0 distinctLeft : DistinctReleaseWord left) -> (0 distinctRight : DistinctReleaseWord right) ->
  (0 intoRight : (item : Nat) -> (0 present : Elem item left) -> Elem item right) ->
  (0 intoLeft : (item : Nat) -> (0 present : Elem item right) -> Elem item left) -> left = right
rankedDistinctUnique [] [] _ _ _ _ _ _ = Refl
rankedDistinctUnique [] (first :: _) _ _ _ _ _ intoLeft = absurd (intoLeft first Here)
rankedDistinctUnique (first :: _) [] _ _ _ _ intoRight _ = absurd (intoRight first Here)
rankedDistinctUnique (a :: leftRest) (b :: rightRest) (RankFirst belowA rankedA) (RankFirst belowB rankedB)
    (DistinctCons aFresh uniqueA) (DistinctCons bFresh uniqueB) intoRight intoLeft =
  align (antisymmetric (atLeast belowA (intoLeft b Here)) (atLeast belowB (intoRight a Here)))
  where
    0 atLeast : {head, item : Nat} -> {tail : List Nat} ->
      (0 lower : {0 other : Nat} -> (0 found : Elem other tail) -> LTE head other) ->
      (0 present : Elem item (head :: tail)) -> LTE head item
    atLeast _ Here = reflexive
    atLeast lower (There rest) = lower rest
    0 align : (0 sameHead : a = b) -> a :: leftRest = b :: rightRest
    align sameHead = trans (cong (\first => first :: leftRest) sameHead)
      (cong (b ::) (rankedDistinctUnique leftRest rightRest rankedA rankedB uniqueA uniqueB
        (\item, present => case intoRight item (There present) of
          Here => void (aFresh (replace {p = \n => Elem n leftRest} (sym sameHead) present))
          There later => later)
        (\item, present => case intoLeft item (There present) of
          Here => void (bFresh (replace {p = \n => Elem n rightRest} sameHead present))
          There later => later)))
