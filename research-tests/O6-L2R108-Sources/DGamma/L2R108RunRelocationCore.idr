module DGamma.L2R108RunRelocationCore

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R108OldSlots
import DGamma.L2R108NativeDecisions
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108RelocationStart
import DGamma.L2R108RunRelocationStart
import DGamma.L2R108ReachedCore
import DGamma.L2R108RunCoreAfterStart

%default total
%unbound_implicits off

||| Fixed arbitrary owner/child; a single supplied late Root and original
||| cut. Return the original first shape refusal or run all six moved edges,
||| without replaying or certifying the original post-Root suffix.
export
runRelocationCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut))
    (ReachedCore owner child root moving (locatedTransition birth) cut prior)
runRelocationCore owner child birth cut prior {initialName} {initialKey} initialValid unique =
  case runRelocationStart owner child birth cut prior {initialName} {initialKey} initialValid unique of
    Left firstRefusal => Left firstRefusal
    Right started => Right (runCoreAfterStart (locatedTransition birth) (locatedAction birth) cut {prior} started)
