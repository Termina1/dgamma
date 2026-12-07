module DGamma.L2R21DependentProgram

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


import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R20DependentFixture
import DGamma.L2R20DependentLifecycle

%default total
%unbound_implicits off

||| The dependency key is genuine: True carries a Bool, False carries Nat.
||| No cast turns the provider's committed value into the other key's data.
public export
ProgramValue : Bool -> Type
ProgramValue True = Bool
ProgramValue False = Nat

||| The provider value decides whether the world flips. The emitted undo
||| captures that exact value; it is not the R20 identity accumulator.
public export
observingComponent : Component Bool ProgramValue Bool String
observingComponent = MkComponent trueDependency (MkCoeffectSpec [] UniqueNil)
  [MkStepEffect (Just 7) run witness]
  where
    flipObserved : Bool -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) ->
      LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)
    flipObserved False local = local
    flipObserved True (MkLocalState ambient table) = MkLocalState (not ambient) table
    run : DepValues Bool ProgramValue [True] -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) ->
      Either String (LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil),
        LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil))
    run (OneDepValue observed NoDepValues) local = Right (flipObserved observed local, flipObserved observed)
    0 commutes : {auto keyEq : DecEq Bool} -> (observed : Bool) ->
      (local : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) (flipObserved observed local) =
        flipObserved observed (normalizeLocal (MkCoeffectSpec [] UniqueNil) local)
    commutes False local = Refl
    commutes True (MkLocalState ambient table) = Refl
    0 twice : (observed : Bool) -> (local : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      flipObserved observed (flipObserved observed local) = local
    twice False local = Refl
    twice True (MkLocalState False table) = Refl
    twice True (MkLocalState True table) = Refl
    0 witness : {auto keyEq : DecEq Bool} -> (caps : DepValues Bool ProgramValue [True]) ->
      (before, after : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      run caps before = Right (after, undo) -> normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness (OneDepValue observed NoDepValues) before _ _ Refl canonical =
      trans (cong (flipObserved observed) (commutes observed before))
        (trans (twice observed (normalizeLocal (MkCoeffectSpec [] UniqueNil) before)) canonical)

public export
programLeaf : Maybe Bool -> Component Bool ProgramValue Bool String
programLeaf Nothing = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []
programLeaf (Just key) = MkComponent (MkCoeffectSpec [] UniqueNil)
  (MkCoeffectSpec [key] (UniqueCons (\none => uninhabited none) UniqueNil)) []

||| Static admissibility classes for this fixture's checked, finite host.
||| A dependent consumer is ranked above the only eligible True provider;
||| an emitter can never be one of the empty-program rank-two leaves.
public export
data ProgramRankClass : List Bool -> List Bool -> Bool -> Nat -> Type where
  RankTrueProvider : {empty : Bool} -> ProgramRankClass [] [True] empty 0
  RankTrueConsumer : {empty : Bool} -> ProgramRankClass [True] [] empty 1
  RankFalseLeaf : ProgramRankClass [] [False] True 2
  RankNeutralLeaf : ProgramRankClass [] [] True 2

public export
classifyProgram : (deps, provisions : List Bool) -> (empty : Bool) ->
  Maybe (rank : Nat ** ProgramRankClass deps provisions empty rank)
classifyProgram [] [True] empty = Just (0 ** RankTrueProvider)
classifyProgram [True] [] empty = Just (1 ** RankTrueConsumer)
classifyProgram [] [False] True = Just (2 ** RankFalseLeaf)
classifyProgram [] [] True = Just (2 ** RankNeutralLeaf)
classifyProgram _ _ _ = Nothing
