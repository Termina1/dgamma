module DGamma.L2R22TripleCases

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect
import Decidable.Decidable
import Decidable.Equality.Core
import Prelude.EqOrd
import Prelude.Num

import DGamma.L2R19PhaseStructure
import DGamma.L2R20Frontier

import DGamma.L2R20ReleaseBarrier

import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireNormalize

import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R18HistoryCut
import DGamma.L2R20RetireFixture
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R21Terminal

import DGamma.L2R21Group
import DGamma.L2R21GroupTerminal
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleFixture
import DGamma.L2R22TripleEpisode

%default total
%unbound_implicits off

||| Three distinct nonempty root provisions [0], [1], [2]. The second and
||| third births each follow their own real native one-Retire delay: the
||| later delay is at a different source after the preceding root is live.
public export
0 triDelayedTail :
  (trace : Transitions (triState 6) (triState 10) **
    OrderedGroupTail (fst triDictionaries) (snd triDictionaries) 0 triBase trace)
triDelayedTail = (_ ** OrderedTailBirth 5 (triLeaf (Just 1))
  (RetireSnoc (RetireEmpty (triState 6)) retireTwo) (gRoot5 triChecks) skipFive
  (OrderedTailBirth 7 (triLeaf (Just 2)) (RetireSnoc (RetireEmpty (triState 8)) retireThree)
    (gRoot7 triChecks) skipSeven (OrderedTailDone (triState 10))))
  where
    0 notOwnerFive : Not (the Nat 0 = 5)
    notOwnerFive Refl impossible
    0 notOwnerSeven : Not (the Nat 0 = 7)
    notOwnerSeven Refl impossible
    0 notTwo : Not (the Nat 2 = 5)
    notTwo Refl impossible
    0 notThree : Not (the Nat 3 = 7)
    notThree Refl impossible
    0 retireTwo : ForeignRetire Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 5 0 (triState 6) (triState 7)
    retireTwo = MkForeignRetire 2 (freshFiber (triLeaf Nothing) (ChildOf 0)) Refl Refl notOwnerFive notTwo Refl (gRetire2 triChecks)
    0 retireThree : ForeignRetire Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 7 0 (triState 8) (triState 9)
    retireThree = MkForeignRetire 3 (freshFiber (triLeaf Nothing) (ChildOf 0)) Refl Refl notOwnerSeven notThree Refl (gRetire3 triChecks)
    0 skipFive : (bound : Nat) -> scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 1)) 0 bound triBase = []
    skipFive 0 = Refl
    skipFive 1 = Refl
    skipFive 2 = Refl
    skipFive 3 = Refl
    skipFive 4 = Refl
    skipFive (S (S (S (S (S later))))) = Refl
    0 skipSeven : (bound : Nat) -> scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 2)) 0 bound triBase = []
    skipSeven 0 = Refl
    skipSeven 1 = Refl
    skipSeven 2 = Refl
    skipSeven 3 = Refl
    skipSeven 4 = Refl
    skipSeven (S (S (S (S (S later))))) = Refl

||| A genuinely checked compacted alternative, with independent provenance
||| for each actual root and both replayed-order child Retire actions after
||| the roots. This declaration alone does not assert an iteration path.
public export
0 triCompactTail : (trace : Transitions (triState 6) (triState 14) **
  ObservedGroupTail Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) triBase trace)
triCompactTail = (_ ** observeDelayedBirth {root = 5} {owner = 0} (triLeaf (Just 1)) (RetireEmpty (triState 6)) (gEarly5 triChecks) skipFive
  (observeDelayedBirth {root = 7} {owner = 0} (triLeaf (Just 2)) (RetireEmpty (triState 11)) (gEarly7 triChecks) skipSeven
    (observeRetirementAfterGroup (RetireSnoc (RetireSnoc (RetireEmpty (triState 12)) retireTwo) retireThree))))
  where
    0 notOwner : Not (the Nat 0 = 7)
    notOwner Refl impossible
    0 notTwo : Not (the Nat 2 = 7)
    notTwo Refl impossible
    0 notThree : Not (the Nat 3 = 7)
    notThree Refl impossible
    0 retireTwo : ForeignRetire Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 7 0 (triState 12) (triState 13)
    retireTwo = MkForeignRetire 2 (freshFiber (triLeaf Nothing) (ChildOf 0)) Refl Refl notOwner notTwo Refl (gTail2 triChecks)
    0 retireThree : ForeignRetire Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 7 0 (triState 13) (triState 14)
    retireThree = MkForeignRetire 3 (freshFiber (triLeaf Nothing) (ChildOf 0)) Refl Refl notOwner notThree Refl (gTail3 triChecks)
    0 skipFive : (bound : Nat) -> scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 1)) 0 bound triBase = []
    skipFive 0 = Refl
    skipFive 1 = Refl
    skipFive 2 = Refl
    skipFive 3 = Refl
    skipFive 4 = Refl
    skipFive (S (S (S (S (S later))))) = Refl
    0 skipSeven : (bound : Nat) -> scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 2)) 0 bound triBase = []
    skipSeven 0 = Refl
    skipSeven 1 = Refl
    skipSeven 2 = Refl
    skipSeven 3 = Refl
    skipSeven 4 = Refl
    skipSeven (S (S (S (S (S later))))) = Refl
