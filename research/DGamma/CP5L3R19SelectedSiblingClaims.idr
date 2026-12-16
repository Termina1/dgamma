module DGamma.CP5L3R19SelectedSiblingClaims

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18CrossedBirthCandidates
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18SelectBirthInPool
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Diagnostic computation on actual native candidates. Feed the two
||| sibling queries to the same three-entry pool and the existing fixture
||| activation ledger. This is not a new producer of matched activations.
public export
0 l3r19SelectedSiblingClaims : Maybe (List (Nat, Nat))
l3r19SelectedSiblingClaims = case (l3r18CrossedBirthCandidates False, l3r18CrossedBirthCandidates True) of
  ((oneL, twoL, _), (oneR, twoR, threeR)) => case select oneL [twoR, threeR, oneR] of
    Right (L3R18OnlyInPool selectedOne) => case select twoL [twoR, threeR, oneR] of
      Right (L3R18OnlyInPool selectedTwo) => Just [(actor oneL, actor selectedOne), (actor twoL, actor selectedTwo)]
      _ => Nothing
    _ => Nothing
  where
    select : L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor False) ->
      List (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor True)) ->
      Either L3R18AnchorFailure (L3R18PoolMatch (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor True)))
    select = l3r18SelectBirthInPool
      (the (DecEq Nat) %search) (the (DecEq (Nat, Nat, List (Nat, Nat, Nat))) %search)
      [(0, 0, 1, 0), (1, 2, 7, 1)] [(0, 0, 1, 0), (1, 2, 7, 1)]
