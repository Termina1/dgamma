module DGamma.L2R111RequestedPayloadResult

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103IsRootInsert
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R110OriginalScannerRefusal
import DGamma.L2R111PayloadWholeRefusal
import DGamma.L2R111RequestedPayloadSuccess

%default total
%unbound_implicits off

||| One caller-requested physical ordinal with the pair held fixed.
||| Refusals report the precise discovery stage; no other slot is searched.
public export
data RequestedPayloadResult : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (0 initialName : DecEq name) -> (0 initialKey : DecEq key) ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> (0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape) -> Nat -> Type where
  RequestedOutside : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
    {0 owner, child : name} -> {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} -> {0 slot : Nat} ->
    (0 beyond : LTE (transitionCount tape) slot) -> RequestedPayloadResult ne ke initialName initialKey owner child orig slot
  RequestedNotRoot : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
    {0 owner, child : name} -> {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} -> {0 slot : Nat} ->
    (seen : NativeEdgeAt tape slot) -> (0 negative : isRootInsert (edgeLabel seen) = False) ->
    RequestedPayloadResult ne ke initialName initialKey owner child orig slot
  RequestedShort : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
    {0 owner, child : name} -> {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} -> {0 slot : Nat} ->
    (hit : RootBirthAt tape slot) -> (0 short : LT (locatedActionOrdinal (rootOccurrence hit)) 5) ->
    RequestedPayloadResult ne ke initialName initialKey owner child orig slot
  RequestedRefused : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
    {0 owner, child : name} -> {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} -> {0 slot : Nat} ->
    (hit : RootBirthAt tape slot) -> (five : FiveBeforeBirth hit) ->
    PayloadWholeRefusal ne ke owner child (rootOccurrence hit) (observedCut five) orig ->
    RequestedPayloadResult ne ke initialName initialKey owner child orig slot
  RequestedReached : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} ->
    {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
    {0 owner, child : name} -> {0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape} -> {0 slot : Nat} ->
    (hit : RootBirthAt tape slot) -> (five : FiveBeforeBirth hit) ->
    RequestedPayloadSuccess ne ke initialName initialKey owner child hit five orig ->
    RequestedPayloadResult ne ke initialName initialKey owner child orig slot
