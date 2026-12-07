module DGamma.L2R22TripleFixture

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

%default total
%unbound_implicits off

||| Three distinct native declaration keys; names and keys are both Nat.
public export
triDictionaries : (DecEq Nat, DecEq Nat)
triDictionaries = (%search, %search)

public export
triLeaf : Maybe Nat -> Component Nat (\key => Unit) Unit String
triLeaf Nothing = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []
triLeaf (Just provision) = MkComponent (MkCoeffectSpec [] UniqueNil)
  (MkCoeffectSpec [provision] (UniqueCons (\member => uninhabited member) UniqueNil)) []

||| The selected episode executes a real nonempty program and its tagged
||| step licenses the release child's actual registration from a fresh name.
public export
triHost : Component Nat (\key => Unit) Unit String
triHost = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil)
  [MkStepEffect (Just 7) (\_, local => Right (local, id)) witness]
  where
    0 witness : {auto keyEq : DecEq Nat} ->
      (caps : DepValues Nat (\key => Unit) []) ->
      (before, after : LocalState Nat (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Nat (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
        LocalState Nat (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      Right {a = String} (before, id) = Right (after, undo) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness caps before _ _ Refl canonical = canonical

||| This host has a singleton child catalog (all tags name the same child
||| component). Only dependency-free components are ranked; an emitter has
||| rank zero, and the empty child program has rank one.
public export
triProtocol : RegistrationProtocol Nat (\key => Unit) Unit String
triProtocol = MkRegistrationProtocol (\_ => Just (triLeaf (Just 0))) rank emitOrder noDependency
  where
    rank : Component Nat (\key => Unit) Unit String -> Maybe Nat
    rank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) = Nothing
    rank (MkComponent (MkCoeffectSpec [] _) _ []) = Just 1
    rank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) = Just 0
    0 emitterRank : (parent : Component Nat (\key => Unit) Unit String) ->
      (step : StepEffect Nat (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (r : Nat) -> (0 inProgram : Elem step (componentProgram parent)) -> (0 ranked : rank parent = Just r) -> 0 = r
    emitterRank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ []) _ _ inProgram _ = absurd inProgram
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) _ _ _ ranked = justInjective ranked
    0 emitOrder : (parent, child : Component Nat (\key => Unit) Unit String) ->
      (step : StepEffect Nat (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> rank parent = Just p -> rank child = Just c ->
      registrationYieldTag step = Just tag -> Just (triLeaf (Just 0)) = Just child -> LT p c
    emitOrder parent child step tag p c inProgram ranked childRanked _ fromCatalog =
      replace {p = \r => LT p r} (justInjective (trans (cong rank (justInjective fromCatalog)) childRanked))
        (replace {p = \r => LT r 1} (emitterRank parent step p inProgram ranked) (LTESucc LTEZero))
    0 noDependency : (provider, consumer : Component Nat (\key => Unit) Unit String) ->
      (p, c : Nat) -> rank provider = Just p -> rank consumer = Just c -> (wanted : Nat) ->
      Elem wanted (dependencies (componentProvisions provider)) -> Elem wanted (dependencies (componentDependencies consumer)) -> LT p c
    noDependency _ (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ _ _ _ needed = absurd needed
    noDependency _ (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked _ _ _ = absurd (nothingIsNotJust ranked)
