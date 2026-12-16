module DGamma.L2R103PhysicalDiscoveryResult

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103IsRootInsert
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardRefusal
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R103CandidateExecution

%default total
%unbound_implicits off

||| One caller-selected physical ordinal, not a search for a compatible cut.
||| Both outcomes at a width-five candidate retain the runtime original tape,
||| the exact birth, and the same observed cut supplied to the R102 path.
public export
data PhysicalDiscoveryResult : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> Transitions a z -> Nat -> Type where
  OrdinalOutside : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 original : Transitions a z} -> {0 slot : Nat} ->
    (0 beyond : LTE (transitionCount original) slot) -> PhysicalDiscoveryResult ne ke original slot
  NotRootAtOrdinal : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 original : Transitions a z} -> {0 slot : Nat} ->
    (seen : NativeEdgeAt original slot) -> (0 negative : isRootInsert (edgeLabel seen) = False) ->
    PhysicalDiscoveryResult ne ke original slot
  PrefixTooShort : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 original : Transitions a z} -> {0 slot : Nat} ->
    (hit : RootBirthAt original slot) -> (0 short : LT (locatedActionOrdinal (rootOccurrence hit)) 5) ->
    PhysicalDiscoveryResult ne ke original slot
  GuardRefused : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 slot : Nat} ->
    (original : Transitions a z) -> (hit : RootBirthAt original slot) -> FiveBeforeBirth hit ->
    OriginalGuardRefusal ne ke original (locatedActionOrdinal (rootOccurrence hit)) ->
    PhysicalDiscoveryResult ne ke original slot
  CandidateTried : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 slot : Nat} ->
    (original : Transitions a z) -> (hit : RootBirthAt original slot) -> (five : FiveBeforeBirth hit) ->
    (0 passed : OriginalGuardsPassed ne ke original (locatedActionOrdinal (rootOccurrence hit))) ->
    CandidateExecution ne ke hit five -> PhysicalDiscoveryResult ne ke original slot
