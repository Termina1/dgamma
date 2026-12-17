module DGamma.CP5L3R28RightChildTwoYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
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
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R28RightChildOne
import DGamma.CP5L3R28RightChildTwo
import DGamma.CP5L3R28RightCursor
import DGamma.CP5L3R28RightReach
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Second declared root yield at the real right child-2 source cut.
public export
0 l3r28RightChildTwoYield : ParentRegistrationYield l3r14CrossedProtocol
  (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 2) (cutState l3r28RightChildTwo)
l3r28RightChildTwoYield = l3r14YieldFromObserved l3r14CrossedProtocol (the (DecEq Nat) %search)
  0 (l3r7FixtureComponent 2) (cutState l3r28RightChildTwo)
  (Just (MkFiber (l3r7FixtureComponent 0) Root False
    (restrictOwnedPreservingOrder @{the (DecEq Void) %search} emptySpec (ownedValues (the (OwnedTable Void (const Unit) emptySpec) emptyOwned)))
    (Reloading (drop 1 (componentProgram (l3r7FixtureComponent 0)))
      (pushLocalUndo @{the (DecEq Void) %search} emptySpec id id) EmptyView)))
  Refl (There Here, (0 ** Refl), (1 ** Refl), (1 ** (Refl, Refl)))
