module DGamma.CP5L3R12CrossedUniqueInsertions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12FixtureUniqueInsertions
import DGamma.CP5UniqueRawNameInsertions
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply the exact original O21 uniqueness premise on either actual run,
||| including repeated raw-name tests across arbitrary parent annotations.
public export
0 l3r12CrossedUniqueInsertions : (side : Bool) ->
  UniqueRawNameInsertions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))
l3r12CrossedUniqueInsertions side = l3r12FixtureUniqueInsertions side (DPair.snd (DPair.snd (l3r7FixtureReach side)))
