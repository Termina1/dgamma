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

||| Canonical peer word for the same verified anchor and distinct actor
||| set. This uses the actual retained-occurrence proofs and rankedness,
||| not equality of scripts, proof terms or interpreter outputs.
export
0 anchoredPlansSameWord : (anchor : Nat) -> {left, right : List Nat} ->
  (planL : AnchoredReleaseWord left anchor) -> (planR : AnchoredReleaseWord right anchor) ->
  (0 uniqueL : DistinctReleaseWord left) -> (0 uniqueR : DistinctReleaseWord right) ->
  (0 intoRight : (item : Nat) -> (0 present : Elem item left) -> Elem item right) ->
  (0 intoLeft : (item : Nat) -> (0 present : Elem item right) -> Elem item left) ->
  rankedActors (rankedPeers planL) ++ [anchor] = rankedActors (rankedPeers planR) ++ [anchor]
anchoredPlansSameWord anchor planL planR uniqueL uniqueR intoRight intoLeft = cong (++ [anchor])
  (rankedDistinctUnique (rankedActors (rankedPeers planL)) (rankedActors (rankedPeers planR))
    (rankedWitness (rankedPeers planL)) (rankedWitness (rankedPeers planR))
    (orderPreservesDistinct (rankProgram (rankedPeers planL)) (pickedDistinct (anchorOccurrence planL) uniqueL))
    (orderPreservesDistinct (rankProgram (rankedPeers planR)) (pickedDistinct (anchorOccurrence planR) uniqueR))
    (\item, present => retainedAcross planL planR uniqueL intoRight item present)
    (\item, present => retainedAcross planR planL uniqueR intoLeft item present))
  where
    0 retainedAcross : {fromWord, toWord : List Nat} ->
      (fromPlan : AnchoredReleaseWord fromWord anchor) -> (toPlan : AnchoredReleaseWord toWord anchor) ->
      (0 unique : DistinctReleaseWord fromWord) ->
      (0 forward : (item : Nat) -> (0 member : Elem item fromWord) -> Elem item toWord) ->
      (item : Nat) -> (0 present : Elem item (rankedActors (rankedPeers fromPlan))) ->
      Elem item (rankedActors (rankedPeers toPlan))
    retainedAcross fromPlan toPlan unique forward item present = returnedOrderMember (rankProgram (rankedPeers toPlan))
      (otherMemberAfterPick (anchorOccurrence toPlan)
        (\same => pickedMissingChosen (anchorOccurrence fromPlan) unique
          (replace {p = \n => Elem n (unrankedPeers fromPlan)} same (originalOrderMember (rankProgram (rankedPeers fromPlan)) present)))
        (forward item (pickedRetainedMember (anchorOccurrence fromPlan) (originalOrderMember (rankProgram (rankedPeers fromPlan)) present))))

||| The raw third child has no provision in common with Root4. Choosing
||| it really yields Nothing, rather than inventing a forced phase.
export
0 keylessTripleAnchorUnsupported : normalizeAnchoredRelease
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 3 4 (anchorComponent True) () (registry (tripleCut 2))
  rawThreeRosterStem tripleOriginal originalTripleRoster tripleReleaseSourceValid rawBeforeRosterQuiet = Nothing
keylessTripleAnchorUnsupported = replace
  {p = \decision => applyAnchoredWordCandidate
    (fst fixtureDictionaries) (snd fixtureDictionaries) 0 3 4 (anchorComponent True) () (registry (tripleCut 2))
    rawThreeRosterStem tripleOriginal originalTripleRoster tripleReleaseSourceValid rawBeforeRosterQuiet decision = Nothing}
  (sym (anchorPlanOnPick (fst fixtureDictionaries) 3 [1,2,3] [1,2] (PickSkip 1 (PickSkip 2 PickFront)) pickedThird)) Refl
  where
    0 notTwo : Not (the Nat 3 = 2)
    notTwo Refl impossible
    0 notOne : Not (the Nat 3 = 1)
    notOne Refl impossible
    0 pickedLast : pickRelease (fst fixtureDictionaries) 3 [2,3] = Yes ([2] ** PickSkip 2 PickFront)
    pickedLast = pickReleasePastHead (fst fixtureDictionaries) 3 2 [3] [] PickFront notTwo
      (pickReleaseAtHead (fst fixtureDictionaries) 3 [])
    0 pickedThird : pickRelease (fst fixtureDictionaries) 3 [1,2,3] = Yes ([1,2] ** PickSkip 1 (PickSkip 2 PickFront))
    pickedThird = pickReleasePastHead (fst fixtureDictionaries) 3 1 [2,3] [2] (PickSkip 2 PickFront) notOne pickedLast
