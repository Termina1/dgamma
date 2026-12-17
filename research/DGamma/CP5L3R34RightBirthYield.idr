module DGamma.CP5L3R34RightBirthYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightCursor
import DGamma.CP5L3R34RightYieldSource
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply the original R14 protocol to the observed right pending cell.
public export
0 l3r34RightBirthYield : ParentRegistrationYield l3r14CrossedProtocol
  (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3)
  (cutState (DPair.fst (DPair.snd l3r34RightBirthCut)))
l3r34RightBirthYield = l3r14YieldFromObserved l3r14CrossedProtocol (the (DecEq Nat) %search)
  0 (l3r7FixtureComponent 3) (cutState (DPair.fst (DPair.snd l3r34RightBirthCut)))
  (Just (MkFiber (l3r7FixtureComponent 1) Root False emptyOwned
    (Reloading (componentProgram (l3r7FixtureComponent 1)) id EmptyView)))
  l3r34RightYieldSource (Here, (1 ** Refl), (2 ** Refl), (2 ** (Refl, Refl)))
