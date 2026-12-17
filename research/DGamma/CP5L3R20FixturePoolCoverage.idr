module DGamma.CP5L3R20FixturePoolCoverage

import DGamma.CP3
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildOneSource
import DGamma.CP5L3R15ChildOneYield
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15ChildThreeSource
import DGamma.CP5L3R15ChildThreeYield
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildTwoSource
import DGamma.CP5L3R15ChildTwoYield
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17ChildOnePrefix
import DGamma.CP5L3R17ChildThreeBirth
import DGamma.CP5L3R17ChildThreePrefix
import DGamma.CP5L3R17ChildTwoBirth
import DGamma.CP5L3R17ChildTwoPrefix
import DGamma.CP5L3R17CrossedExternalRoot
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18CrossedBirthCandidates
import DGamma.CP5L3R18NativeBirthPath
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import DGamma.CP5L3R18SelectBirthInPool
import DGamma.CP5L3R20ActivationLedgers
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20FixtureActivationPairs
import DGamma.CP5L3R20FixtureCandidate
import DGamma.CP5L3R20FixtureNativeOpenings
import DGamma.CP5L3R20FixturePool
import DGamma.CP5L3R20FixtureSelect
import DGamma.CP5L3R20GeneratedInsertions
import DGamma.CP5L3R20SelectFromPairs
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Calculus
import DGamma.Coeffects
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The pool covers exactly the generated insertions in either actual
||| R7 action word (the checked word is the index of its tape evidence).
||| This stamp census is distinct from residency or matching eligibility.
public export
0 l3r20FixturePoolCoverage : (side : Bool) -> (stamp : (Nat, Nat)) ->
  ( Elem stamp (l3r20GeneratedInsertions 0 (l3r7FixtureWord side)) ->
      Elem stamp (map (\row => (actor row, birthSite row)) (l3r20FixturePool side)),
    Elem stamp (map (\row => (actor row, birthSite row)) (l3r20FixturePool side)) ->
      Elem stamp (l3r20GeneratedInsertions 0 (l3r7FixtureWord side)) )
l3r20FixturePoolCoverage side stamp = (forward, backward)
  where
    0 nativeSites : (selected : Bool) ->
      l3r20GeneratedInsertions 0 (l3r7FixtureWord selected) = [(1, 2), (2, 4), (3, 8)]
    nativeSites False = Refl
    nativeSites True = Refl

    0 poolSites : map (\row => (actor row, birthSite row)) (l3r20FixturePool side) = [(2, 4), (3, 8), (1, 2)]
    poolSites = Refl

    0 atEnd : (head : (Nat, Nat)) -> (rest : List (Nat, Nat)) -> Elem head (rest ++ [head])
    atEnd _ [] = Here
    atEnd head (_ :: rest) = There (atEnd head rest)

    0 onLeft : {point : (Nat, Nat)} -> (rest : List (Nat, Nat)) -> (extra : (Nat, Nat)) ->
      Elem point rest -> Elem point (rest ++ [extra])
    onLeft [] _ found = void (uninhabited found)
    onLeft (_ :: _) _ Here = Here
    onLeft (_ :: rest) extra (There found) = There (onLeft rest extra found)

    0 rotate : {point : (Nat, Nat)} -> (first : (Nat, Nat)) -> (rest : List (Nat, Nat)) ->
      Elem point (first :: rest) -> Elem point (rest ++ [first])
    rotate first rest Here = atEnd first rest
    rotate first rest (There later) = onLeft rest first later

    0 forward : Elem stamp (l3r20GeneratedInsertions 0 (l3r7FixtureWord side)) ->
      Elem stamp (map (\row => (actor row, birthSite row)) (l3r20FixturePool side))
    forward site = replace {p = Elem stamp} (sym poolSites)
      (rotate (1, 2) [(2, 4), (3, 8)] (replace {p = Elem stamp} (nativeSites side) site))

    0 backward : Elem stamp (map (\row => (actor row, birthSite row)) (l3r20FixturePool side)) ->
      Elem stamp (l3r20GeneratedInsertions 0 (l3r7FixtureWord side))
    backward row = replace {p = Elem stamp} (sym (nativeSites side))
      (rotate (3, 8) [(1, 2), (2, 4)]
        (rotate (2, 4) [(3, 8), (1, 2)] (replace {p = Elem stamp} poolSites row)))
