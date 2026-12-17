module DGamma.CP5L3R21BirthYield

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
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21BirthSource
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the same previously checked executable protocol on both originals.
||| The actual pending Root0 step yields tag 2, the catalog's empty child.
public export
0 l3r21BirthYield : (side : Bool) -> ParentRegistrationYield l3r14CrossedProtocol
  (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3)
  (cutState (DPair.fst (DPair.snd (l3r21BirthCut side))))
l3r21BirthYield side = l3r14YieldFromObserved l3r14CrossedProtocol (the (DecEq Nat) %search)
  0 (l3r7FixtureComponent 3) (cutState (DPair.fst (DPair.snd (l3r21BirthCut side))))
  (Just (MkFiber (l3r7FixtureComponent 1) Root False emptyOwned
    (Reloading (componentProgram (l3r7FixtureComponent 1)) id EmptyView)))
  (l3r21BirthSource side) (Here, (1 ** Refl), (2 ** Refl), (2 ** (Refl, Refl)))
