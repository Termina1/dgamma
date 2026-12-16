module DGamma.L2R22TripleEpisode

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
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

%default total
%unbound_implicits off

||| Begin0 is a child's own lifecycle (parent6); its own hosted Child1 is
||| generated in the same core, and its actual last ORemove releases key 0.
public export
0 triReleaseEpisode : ReleaseEpisode Nat Nat Unit String (\key => Unit)
  (fst triDictionaries) (snd triDictionaries) 0 (triLeaf (Just 0)) (triState 0) (triState 5)
triReleaseEpisode = MkReleaseEpisode (triState 0) (triState 1) (triState 4) NoTransitions
  (MkBeginStep (gBegin triChecks))
  (MoreTransitions spawn (MoreTransitions finish (MoreTransitions retire NoTransitions)))
  1 (retireFiber (freshFiber (triLeaf (Just 0)) (ChildOf 0))) 0 (gRemove1 triChecks) NoLifecycleByEnd
  (ExtendedYieldedRegistrationStep spawn (MoreTransitions finish (MoreTransitions retire NoTransitions)) Refl
    (ExtendedLifecycleStep finish (MoreTransitions retire NoTransitions) Refl Refl
      (ExtendedChildRetireStep retire NoTransitions 1 (freshFiber (triLeaf (Just 0)) (ChildOf 0))
        Refl Refl Refl ExtendedLifecycleEnd)))
  (EarlierLifeThere spawn (EarlierLifeHere finish (MoreTransitions retire NoTransitions) Refl Refl))
  (InstalledStep (OInsert 1 (ChildOf 0) (triLeaf (Just 0))) OInsertTag (gSpawn triChecks) _ Refl
    (InstalledStep (LAdvance 0) LFinishTag (gFinish triChecks) _ Refl
      (InstalledStep (ORetire 1) ORetireTag (gRetire1 triChecks) NoTransitions Refl (InstalledEnd Refl))))
  Refl Refl Here Here
  where
    0 spawn : Transition (triState 1) (triState 2)
    spawn = Fired (fst triDictionaries) (snd triDictionaries) (OInsert 1 (ChildOf 0) (triLeaf (Just 0)))
      OInsertTag (gSpawn triChecks)
    0 finish : Transition (triState 2) (triState 3)
    finish = Fired (fst triDictionaries) (snd triDictionaries) (LAdvance 0) LFinishTag (gFinish triChecks)
    0 retire : Transition (triState 3) (triState 4)
    retire = Fired (fst triDictionaries) (snd triDictionaries) (ORetire 1) ORetireTag (gRetire1 triChecks)

||| Reify exactly the source episode. No availability data are chosen.
public export
0 triBase : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Nat Unit String (\key => Unit)
  (episodePrefixTrace triReleaseEpisode)
triBase = reify (episodePrefixTrace triReleaseEpisode)
  where
    0 reify : {first, last : SystemState Nat Nat (\key => Unit) Unit String} -> (trace : Transitions first last) ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Nat Unit String (\key => Unit) trace
    reify {first} NoTransitions = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first
    reify {first} (MoreTransitions step rest) = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first step rest (reify rest)

||| Only the actual ORemove1 at slot 4 releases key 0 in the prefix.
public export
0 triReady : ReleaseCompletePrefix Nat Nat Unit String (\key => Unit)
  (fst triDictionaries) (snd triDictionaries) 0 (triLeaf (Just 0)) triBase
triReady = MkReleaseCompletePrefix 4 Refl Refl [Refl, Refl, Refl, Refl, Refl] scanned Refl Refl
  where
    0 scanned : (bound : Nat) -> (0 afterPrefix : LTE 5 bound) ->
      scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 0)) 0 bound triBase = [4]
    scanned (S (S (S (S (S bound))))) afterPrefix = Refl
    scanned 4 (LTESucc (LTESucc (LTESucc (LTESucc tooShort)))) = absurd tooShort
    scanned 3 (LTESucc (LTESucc (LTESucc tooShort))) = absurd tooShort
    scanned 2 (LTESucc (LTESucc tooShort)) = absurd tooShort
    scanned 1 (LTESucc tooShort) = absurd tooShort
    scanned 0 tooShort = absurd tooShort
