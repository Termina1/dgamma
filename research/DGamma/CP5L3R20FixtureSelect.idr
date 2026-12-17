module DGamma.CP5L3R20FixtureSelect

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
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R20FixtureCandidate
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20FixtureActivationPairs
import DGamma.CP5L3R20SelectFromPairs
import Data.Fin
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Diagnostic selector on the authentic paired activations, with the
||| pool parameter still explicit so a duplicated hit cannot be hidden.
public export
0 l3r20FixtureSelect : (sideL, sideR : Bool) -> Fin 3 ->
  List (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor sideR)) ->
  Either L3R18AnchorFailure (L3R18PoolMatch (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor sideR)))
l3r20FixtureSelect sideL sideR role = l3r20SelectFromPairs
  (the (DecEq Nat) %search) (the (DecEq (Nat, Nat, List (Nat, Nat, Nat))) %search)
  (l3r20FixtureActivationPairs sideL sideR) (l3r20FixtureCandidate sideL role)
