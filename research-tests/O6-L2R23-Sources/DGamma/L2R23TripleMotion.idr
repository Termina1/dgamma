module DGamma.L2R23TripleMotion

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R21Episode
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleCases
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayPhases
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The original two-delay cursor of the actual generated-child fixture.
||| Its later roots have nonempty disjoint provision sets [1] and [2].
public export
0 tripleNativeCursor : TwoBirthRun Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
  5 7 0 (triLeaf (Just 1)) (triLeaf (Just 2)) 1 1 0 (triState 6)
tripleNativeCursor = MkTwoBirthRun (triState 7) (triState 8) (triState 9) (triState 10) (triState 10)
  (MoreTransitions (foreignRetireEdge firstRetire) NoTransitions)
  (RetireSnoc (RetireEmpty (triState 6)) firstRetire) (gRoot5 triChecks)
  (MoreTransitions (foreignRetireEdge secondRetire) NoTransitions)
  (RetireSnoc (RetireEmpty (triState 8)) secondRetire) (gRoot7 triChecks)
  NoTransitions (RetireEmpty (triState 10))
  where
    0 ownerFive : Not (the Nat 0 = 5)
    ownerFive Refl impossible
    0 ownerSeven : Not (the Nat 0 = 7)
    ownerSeven Refl impossible
    0 childTwo : Not (the Nat 2 = 5)
    childTwo Refl impossible
    0 childThree : Not (the Nat 3 = 7)
    childThree Refl impossible
    0 firstRetire : ForeignRetire Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 5 0 (triState 6) (triState 7)
    firstRetire = MkForeignRetire 2 (freshFiber (triLeaf Nothing) (ChildOf 0)) Refl Refl ownerFive childTwo Refl (gRetire2 triChecks)
    0 secondRetire : ForeignRetire Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 7 0 (triState 8) (triState 9)
    secondRetire = MkForeignRetire 3 (freshFiber (triLeaf Nothing) (ChildOf 0)) Refl Refl ownerSeven childThree Refl (gRetire3 triChecks)

||| Literal common release prefix and immutable seed birth in this fixture.
public export
0 tripleSeedPrefix : Transitions (triState 0) (triState 6)
tripleSeedPrefix = appendTransitions (episodePrefixTrace triReleaseEpisode)
  (MoreTransitions (Fired (fst triDictionaries) (snd triDictionaries) (OInsert 4 Root (triLeaf (Just 0))) OInsertTag (gRoot4 triChecks)) NoTransitions)
