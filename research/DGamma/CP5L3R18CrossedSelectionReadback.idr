module DGamma.CP5L3R18CrossedSelectionReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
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

||| Read back raw stamps after selecting from actual candidates. The fixture
||| supplies two paired activation classes for its known common birth prefix.
||| A second ledger opening used only in the collision test is adversarial
||| ledger input, not a claim that the fixture has a second root activation.
public export
0 l3r18CrossedSelectionReadback : Nat -> Either L3R18AnchorFailure (L3R18PoolMatch (Nat, Nat))
l3r18CrossedSelectionReadback test = case (l3r18CrossedBirthCandidates False, l3r18CrossedBirthCandidates True) of
  ((oneL, _, threeL), (oneR, twoR, threeR)) =>
    case test of
      0 => run oneL [twoR, threeR, oneR] ledger ledger
      1 => run oneL [twoR, threeR] ledger ledger
      2 => run oneL [oneR, twoR, oneR] ledger ledger
      3 => run oneL [oneR, twoR] ledger []
      4 => run oneL [oneR] ledger [(0, 0, 1, 0), (0, 0, 9, 0)]
      5 => run oneL [oneR] ledger [(0, 0, 1, 0), (0, 0, 1, 2)]
      _ => run threeL [oneR, twoR, threeR] ledger ledger
  where
    ledger : List (Nat, Nat, Nat, Nat)
    ledger = [(0, 0, 1, 0), (1, 2, 7, 1)]

    stamp : L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor True) -> (Nat, Nat)
    stamp row = (actor row, birthSite row)

    run : L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor False) ->
      List (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor True)) ->
      List (Nat, Nat, Nat, Nat) -> List (Nat, Nat, Nat, Nat) ->
      Either L3R18AnchorFailure (L3R18PoolMatch (Nat, Nat))
    run query pool leftLedger rightLedger = case l3r18SelectBirthInPool
      (the (DecEq Nat) %search) (the (DecEq (Nat, Nat, List (Nat, Nat, Nat))) %search)
      leftLedger rightLedger query pool of
        Left failure => Left failure
        Right L3R18Unmatched => Right L3R18Unmatched
        Right (L3R18OnlyInPool one) => Right (L3R18OnlyInPool (stamp one))
        Right (L3R18Ambiguous first second rest) => Right (L3R18Ambiguous (stamp first) (stamp second) (map stamp rest))
