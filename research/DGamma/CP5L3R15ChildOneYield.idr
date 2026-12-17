module DGamma.CP5L3R15ChildOneYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildOneSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply CP3 provenance at the actual cursor using its separately checked
||| lookup, with membership and rank/catalog checks on the observed cell.
public export
0 l3r15ChildOneYield : (side : Bool) -> ParentRegistrationYield l3r14CrossedProtocol
  (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 1) (cutState (l3r15ChildOneCursor side))
l3r15ChildOneYield side = l3r14YieldFromObserved l3r14CrossedProtocol (the (DecEq Nat) %search)
  0 (l3r7FixtureComponent 1) (cutState (l3r15ChildOneCursor side))
  (Just (MkFiber (l3r7FixtureComponent 0) Root False emptyOwned
    (Reloading (componentProgram (l3r7FixtureComponent 0)) id EmptyView)))
  (l3r15ChildOneSource side) (Here, (0 ** Refl), (1 ** Refl), (0 ** (Refl, Refl)))
