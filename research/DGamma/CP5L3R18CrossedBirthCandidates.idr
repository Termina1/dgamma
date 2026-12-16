module DGamma.CP5L3R18CrossedBirthCandidates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15ChildOneYield
import DGamma.CP5L3R15ChildTwoYield
import DGamma.CP5L3R15ChildThreeYield
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17ChildTwoBirth
import DGamma.CP5L3R17ChildThreeBirth
import DGamma.CP5L3R17CrossedExternalRoot
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18NativeBirthPath
import Decidable.Equality
import Decidable.Decidable

import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildOneSource
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15ChildThreeSource
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildTwoSource
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R17ChildOnePrefix
import DGamma.CP5L3R17ChildThreePrefix
import DGamma.CP5L3R17ChildTwoPrefix
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17PendingSlot
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat

%default total
%unbound_implicits off

||| Actual candidates on either original: Child1 and Child2 share the
||| parent's native activation but differ by pending slot and tag. Child3
||| has the additional Child1 ancestor and its own actual Begin anchor.
public export
0 l3r18CrossedBirthCandidates : (side : Bool) ->
  ( L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side),
    L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side),
    L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side) )
l3r18CrossedBirthCandidates side = case l3r12FixtureActivations side of
  (openingOne, openingTwo, openingThree) =>
    ( MkL3R18BirthCandidate 1 2 0 0 [(0, 0, 0, 0, 1)] (l3r7FixtureComponent 1)
        (L3R17BornGenerated (l3r17ChildOneBirth side)) (onePath openingOne),
      MkL3R18BirthCandidate 2 4 0 0 [(1, 1, 0, 0, 1)] (l3r7FixtureComponent 2)
        (L3R17BornGenerated (l3r17ChildTwoBirth side))
        (L3R18PathGenerated (l3r17ChildTwoBirth side) openingTwo (L3R18PathExternal (l3r17CrossedExternalRoot side))),
      MkL3R18BirthCandidate 3 8 0 0 [(0, 2, 1, 2, 7), (0, 0, 0, 0, 1)] (l3r7FixtureComponent 3)
        (L3R17BornGenerated (l3r17ChildThreeBirth side))
        (L3R18PathGenerated (l3r17ChildThreeBirth side) openingThree (onePath openingOne)) )
  where
    0 onePath : eventParentActivation (registrationEventAt @{the (DecEq Nat) %search} 2
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord side))
      1 0 (l3r7FixtureComponent 1)) = Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1) ->
      L3R18NativeBirthPath (L3R17BornGenerated (l3r17ChildOneBirth side)) 0 0 [(0, 0, 0, 0, 1)]
    onePath opening = L3R18PathGenerated (l3r17ChildOneBirth side) opening
      (L3R18PathExternal (l3r17CrossedExternalRoot side))
